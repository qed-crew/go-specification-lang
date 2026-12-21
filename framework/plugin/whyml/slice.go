package whyml

import (
	"fmt"
	"strings"
)

// go_cap is the capacity visible through this header, not the physical
// backing length. A full slice expression can reduce it independently.
const slicePrelude = `
type go_slice 'a = {
  go_base: option 'a; go_off: int; go_len: int; go_cap: int;
} invariant { 0 <= go_off /\ 0 <= go_len <= go_cap }
  invariant { go_base = None -> go_cap = 0 /\ go_off = 0 }
  by { go_base = None; go_off = 0; go_len = 0; go_cap = 0 }

let function go_nil () : go_slice 'a =
  { go_base = None; go_off = 0; go_len = 0; go_cap = 0 }

let function go_header (a: 'a) (n c: int) : go_slice 'a
  requires { [@expl:slice length and capacity] 0 <= n <= c }
  ensures { result.go_base = Some a /\ result.go_off = 0 /\ result.go_len = n /\ result.go_cap = c }
= { go_base = Some a; go_off = 0; go_len = n; go_cap = c }

let function go_reslice (s: go_slice 'a) (lo hi limit: int) : go_slice 'a
  requires { [@expl:slice bounds] 0 <= lo <= hi <= limit <= s.go_cap }
  ensures { result.go_base = s.go_base /\ result.go_off = s.go_off + lo }
  ensures { result.go_len = hi - lo /\ result.go_cap = limit - lo }
= { s with go_off = s.go_off + lo; go_len = hi - lo; go_cap = limit - lo }
`

// A logical view lets the Why3 permutation library operate on precisely
// the visible interval, including when the old and new offsets differ.
const permutationPrelude = `
use array.Array
use array.ArrayExchange
use map.MapExchange as MX

let lemma go_view_exchange (a b: array 'a) (i j: int)
  requires { a.length = b.length /\ 0 <= i < a.length /\ 0 <= j < a.length }
  requires { a[i] = b[j] /\ a[j] = b[i] }
  requires { forall k: int. 0 <= k < a.length -> k <> i -> k <> j -> a[k] = b[k] }
  ensures { exchange a b i j }
= assert { MX.exchange a.elts b.elts 0 a.length i j }

use array.ArrayPermut

val ghost function go_view (data: M.map int 'a) (s: go_slice 'b) : array 'a
  ensures { result.length = s.go_len }
  ensures { forall i: int. result[i] = M.get data (s.go_off + i) }
`

const blitPrelude = `
let function go_blit (dst: M.map int 'a) (d: int) (src: M.map int 'a) (s n: int) : M.map int 'a =
  fun i -> if d <= i && i < d + n then M.get src (s + i - d) else M.get dst i
`

type sliceOps struct {
	data, index, address, copy, append, swap bool
}

func (l *layout) elementAddress() string {
	l.sliceOps.address = true
	l.elem.elem.project(l.elem, "")
	return "go_at_" + l.name
}

func (l *layout) get() string {
	l.sliceOps.index = true
	return "go_get_" + l.name
}

func (l *layout) data(h, s string) string {
	l.sliceOps.data = true
	return "(go_data_" + l.name + " " + h + " " + s + ")"
}

func (l *layout) sliceHelpers(b *strings.Builder) {
	ops := l.sliceOps
	n, vec, elem := l.name, l.elem, l.elem.elem
	if ops.data || ops.index || ops.copy || ops.append || ops.swap {
		fmt.Fprintf(b, `
let function go_data_%s (h: go_heap) (s: %s) : %s = [@inline:trivial]
  match s.go_base with
  | None -> %s
  | Some a -> go_load_%s h a
  end
`, n, l.why(), vec.why(), vec.zero(), vec.name)
	}
	if ops.index || ops.swap {
		fmt.Fprintf(b, `
let function go_get_%s (h: go_heap) (s: %s) (i: int) : %s
  requires { [@expl:slice index in bounds] 0 <= i < s.go_len }
= [@inline:trivial] M.get (go_data_%s h s) (s.go_off + i)
`, n, l.why(), elem.why(), n)
	}
	if ops.address {
		fmt.Fprintf(b, `
let function go_at_%s (s: %s) (i: int) : %s
  requires { [@expl:slice index in bounds] 0 <= i < s.go_len }
= [@inline:trivial] Index_%s (go_deref s.go_base) (s.go_off + i)
`, n, l.why(), elem.address(), vec.name)
	}
	if ops.copy {
		// Read both maps in the pre-state. This is memmove even when dst
		// and src are overlapping views of the same backing store.
		fmt.Fprintf(b, `
let go_copy_%[1]s (ref h: go_heap) (dst src: %[2]s) : int
  ensures { result = (if dst.go_len < src.go_len then dst.go_len else src.go_len) }
  ensures { h = if result = 0 then old h else
    go_store_%[3]s (old h) (go_deref dst.go_base)
      (go_blit (go_data_%[1]s (old h) dst) dst.go_off (go_data_%[1]s (old h) src) src.go_off result) }
= let n = if dst.go_len < src.go_len then dst.go_len else src.go_len in
  if n > 0 then
    h <- go_store_%[3]s h (go_deref dst.go_base)
      (go_blit (go_data_%[1]s h dst) dst.go_off (go_data_%[1]s h src) src.go_off n);
  n
`, n, l.why(), vec.name)
	}
	if ops.append {
		// Express the full post-state, including fresh zeroed spare capacity.
		// There is deliberately no upper bound or doubling assumption.
		fmt.Fprintf(b, `
let go_append_%[1]s (ref h: go_heap) (s: %[2]s) (src: %[4]s) (off n: int) : %[2]s
  requires { n >= 0 }
  ensures { result.go_len = s.go_len + n }
  ensures { n = 0 -> result = s /\ h = old h }
  ensures { n > 0 /\ result.go_len <= s.go_cap ->
    result.go_base = s.go_base /\ result.go_off = s.go_off /\ result.go_cap = s.go_cap /\
    h = go_store_%[3]s (old h) (go_deref s.go_base)
      (go_blit (go_data_%[1]s (old h) s) (s.go_off + s.go_len) src off n) }
  ensures { result.go_len > s.go_cap ->
    result.go_base = Some (Root_%[3]s (old h).go_next) /\ result.go_off = 0 /\
    h = go_store_%[3]s { (old h) with go_next = (old h).go_next + 1 } (Root_%[3]s (old h).go_next)
      (go_blit (go_blit %[5]s 0 (go_data_%[1]s (old h) s) s.go_off s.go_len) s.go_len src off n) }
= let size = s.go_len + n in
  if n = 0 then s else
  if size <= s.go_cap then begin
    h <- go_store_%[3]s h (go_deref s.go_base)
      (go_blit (go_data_%[1]s h s) (s.go_off + s.go_len) src off n);
    { s with go_len = size }
  end else begin
    let candidate = any int in
    let c = if candidate >= size then candidate else size in
    let prefix = go_blit %[5]s 0 (go_data_%[1]s h s) s.go_off s.go_len in
    let a = go_alloc_%[3]s h (go_blit prefix s.go_len src off n) in
    go_header a size c
  end
`, n, l.why(), vec.name, vec.why(), vec.zero())
	}
	if ops.swap {
		fmt.Fprintf(b, `
let go_swap_%[1]s (ref h: go_heap) (s: %[2]s) (i j: int) : unit
  requires { [@expl:slice index in bounds] 0 <= i < s.go_len /\ 0 <= j < s.go_len }
  ensures { go_get_%[1]s h s i = go_get_%[1]s (old h) s j }
  ensures { go_get_%[1]s h s j = go_get_%[1]s (old h) s i }
  ensures { forall k:int. 0 <= k < s.go_len -> i <> k -> j <> k ->
    go_get_%[1]s h s k = go_get_%[1]s (old h) s k }
  ensures { exchange (go_view (go_data_%[1]s (old h) s) s) (go_view (go_data_%[1]s h s) s) i j }
  ensures { let m = go_data_%[1]s (old h) s in
    let x = s.go_off + i in let y = s.go_off + j in
    h = go_store_%[3]s (old h) (go_deref s.go_base) (go_put (go_put m x (M.get m y)) y (M.get m x)) }
= let m = go_data_%[1]s h s in
  let x = s.go_off + i in let y = s.go_off + j in
  h <- go_store_%[3]s h (go_deref s.go_base) (go_put (go_put m x (M.get m y)) y (M.get m x))
`, n, l.why(), vec.name)
	}
}
