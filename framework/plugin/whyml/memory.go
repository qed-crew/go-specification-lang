package whyml

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

// The heap is one auto-dereferenced WhyML ref. Its contents are immutable,
// so old go_h snapshots every partition together. A typed address is either
// a fresh root or a projection from another typed address. Only projections
// constructed by this translation unit need constructors. No casts, invalid
// paths or universal value type are needed.
func (t *translator) initMemory(groups [][]*funcDecl) {
	t.mem = memory{
		specCells: make(map[types.Object]bool),
		types:     make(map[types.Type]*layout),
		vectors:   make(map[*layout]*layout),
		heap:      make(map[*types.Func]bool),
	}
	// Groups are in callee-first order. Thread the same ref through recursive
	// groups and through wrappers with no memory operands of their own.
	for _, group := range groups {
		needed := false
		for _, f := range group {
			if t.annotationAddresses(f.decl) {
				needed = true
			}
			ast.Inspect(f.decl, func(n ast.Node) bool {
				if e, ok := n.(ast.Expr); ok {
					if ty := t.info.TypeOf(e); ty != nil && containsReference(ty) {
						needed = true
					}
				}
				if c, ok := n.(*ast.CallExpr); ok && t.mem.heap[t.calledFunc(c)] {
					needed = true
				}
				return !needed
			})
		}
		for _, f := range group {
			t.mem.heap[f.obj] = needed
		}
	}
}

func containsReference(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Pointer, *types.Slice:
		return true
	case *types.Array:
		return containsReference(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if containsReference(f.Type()) {
				return true
			}
		}
	case *types.Tuple:
		for v := range u.Variables() {
			if containsReference(v.Type()) {
				return true
			}
		}
	}
	return false
}

// Walk in dependency order. A field/element address depends on its parent,
// but record values depend on their children. Pointers and slices refer only
// to address types, so a linked list does not create recursive WhyML records.
func (m *memory) ordered(addresses bool) []*layout {
	var out []*layout
	seen := map[*layout]bool{}
	var visit func(*layout)
	visit = func(l *layout) {
		if seen[l] {
			return
		}
		seen[l] = true
		if addresses {
			for _, p := range l.parents {
				visit(p.parent)
			}
		} else {
			for _, f := range l.fields {
				visit(f.typ)
			}
			if l.rule == ArrayCopy {
				visit(l.elem)
			}
		}
		if addresses && l.stored || !addresses && l.rule == RecordCopy {
			out = append(out, l)
		}
	}
	for _, l := range m.layouts {
		visit(l)
	}
	return out
}

const mapPrelude = `
use map.Map as M
use map.Const as C

val function go_put (a: M.map int 'a) (i: int) (v: 'a) : M.map int 'a
  ensures { result = M.set a i v }

let function go_bound (n i: int) : int
  requires { [@expl:array index in bounds] 0 <= i < n }
= i
`

const pointerPrelude = `
use option.Option

let function go_deref (p: option 'a) : 'a
  requires { [@expl:nil pointer dereference] p <> None }
  ensures { p = Some result }
= match p with None -> absurd | Some a -> a end

val predicate go_equal (p q: option 'a)
  ensures { result <-> p = q }
`

func (m *memory) declarations() string {
	var b strings.Builder
	m.completePaths()
	addrs := m.ordered(true)
	if len(m.vectors) > 0 || len(addrs) > 0 {
		b.WriteString(mapPrelude)
	}
	if len(addrs) > 0 {
		b.WriteString(pointerPrelude)
	}
	if m.slices {
		b.WriteString(slicePrelude)
	}
	for _, l := range m.layouts {
		if m.blit || l.sliceOps.append || l.sliceOps.copy {
			b.WriteString(blitPrelude)
			break
		}
	}
	if m.permutation {
		b.WriteString(permutationPrelude)
	}
	for _, l := range addrs {
		fmt.Fprintf(&b, "\ntype %s = Root_%s int\n", l.address(), l.name)
		for _, p := range l.parents {
			fmt.Fprintf(&b, "  | %s %s", p.constructor(), p.parent.address())
			if p.field == "" {
				b.WriteString(" int")
			}
			b.WriteString("\n")
		}
	}
	for _, l := range m.ordered(false) {
		if len(l.fields) == 0 {
			fmt.Fprintf(&b, "\ntype %s = Empty_%s\n", l.why(), l.name)
			continue
		}
		fmt.Fprintf(&b, "\ntype %s = {\n", l.why())
		for _, f := range l.fields {
			fmt.Fprintf(&b, "  %s: %s;\n", f.name, f.typ.why())
		}
		b.WriteString("}\n")
	}
	for _, eq := range m.equalities {
		b.WriteString("\n" + eq.def)
	}
	heap := false
	for _, needed := range m.heap {
		heap = heap || needed
	}
	if heap {
		b.WriteString("\ntype go_heap = {\n  go_next: int;\n")
		for _, l := range addrs {
			fmt.Fprintf(&b, "  go_mem_%s: M.map int %s;\n", l.name, l.why())
		}
		b.WriteString("}\n")
	}
	if m.frames {
		m.framePredicate(&b, addrs)
	}
	for _, l := range addrs {
		l.accessors(&b)
	}
	for _, l := range m.layouts {
		if l.rule == HeaderCopy {
			l.sliceHelpers(&b)
		}
	}
	return b.String()
}

func (l *layout) accessors(b *strings.Builder) {
	n, addr, typ := l.name, l.address(), l.why()
	fmt.Fprintf(b, `
let function go_root_%[1]s (p: %[2]s) : int = [@inline:trivial]
  match p with
  | Root_%[1]s k -> k
`, n, addr)
	for _, p := range l.parents {
		arg := "a"
		if p.field == "" {
			arg += " _"
		}
		fmt.Fprintf(b, "  | %s %s -> go_root_%s a\n", p.constructor(), arg, p.parent.name)
	}
	fmt.Fprintf(b, `  end

let function go_load_%[1]s (h: go_heap) (p: %[2]s) : %[3]s = [@inline:trivial]
  match p with
  | Root_%[1]s k -> M.get h.go_mem_%[1]s k
`, n, addr, typ)
	for _, p := range l.parents {
		if p.field == "" {
			fmt.Fprintf(b, "  | %s a i -> M.get (go_load_%s h a) i\n", p.constructor(), p.parent.name)
		} else {
			fmt.Fprintf(b, "  | %s a -> (go_load_%s h a).%s\n", p.constructor(), p.parent.name, p.field)
		}
	}
	fmt.Fprintf(b, `  end

let function go_store_%[1]s (h: go_heap) (p: %[2]s) (v: %[3]s) : go_heap = [@inline:trivial]
  match p with
  | Root_%[1]s k -> { h with go_mem_%[1]s = go_put h.go_mem_%[1]s k v }
`, n, addr, typ)
	for _, p := range l.parents {
		if p.field == "" {
			fmt.Fprintf(b, "  | %s a i -> go_store_%s h a (go_put (go_load_%s h a) i v)\n", p.constructor(), p.parent.name, p.parent.name)
		} else {
			fmt.Fprintf(b, "  | %s a -> go_store_%s h a { (go_load_%s h a) with %s = v }\n", p.constructor(), p.parent.name, p.parent.name, p.field)
		}
	}
	b.WriteString("  end\n")
	if l.allocated {
		fmt.Fprintf(b, `
let go_alloc_%[1]s (ref h: go_heap) (v: %[3]s) : %[2]s
  ensures { result = Root_%[1]s (old h).go_next }
  ensures { h = go_store_%[1]s { (old h) with go_next = (old h).go_next + 1 } result v }
= let a = Root_%[1]s h.go_next in
  h <- go_store_%[1]s { h with go_next = h.go_next + 1 } a v;
  a
`, n, addr, typ)
	}
}

func (l *layout) allocate(value string) string {
	l.stored, l.allocated = true, true
	return "(go_alloc_" + l.name + " go_h " + value + ")"
}

func (l *layout) load(addr string) string {
	l.stored = true
	return "(go_load_" + l.name + " go_h " + addr + ")"
}

func (l *layout) store(addr, value string) string {
	l.stored = true
	return "go_h <- go_store_" + l.name + " go_h " + addr + " " + value + ";"
}

// An incoming pointer may point into another argument even if the caller
// isn't in this file. Include every path between addressable layouts, e.g.
// (*Outer, *int) where Outer contains an inner record with an int field.
func (m *memory) completePaths() {
	reachable := make(map[*layout]bool)
	var target func(*layout) bool
	target = func(l *layout) bool {
		if l.stored || reachable[l] {
			return true
		}
		if l.rule == ArrayCopy && target(l.elem) {
			reachable[l] = true
		}
		for _, f := range l.fields {
			if target(f.typ) {
				reachable[l] = true
			}
		}
		return reachable[l]
	}
	visited := make(map[*layout]bool)
	var visit func(*layout)
	visit = func(l *layout) {
		if visited[l] {
			return
		}
		visited[l] = true
		if l.rule == ArrayCopy && target(l.elem) {
			l.elem.project(l, "")
			visit(l.elem)
		}
		for _, f := range l.fields {
			if target(f.typ) {
				f.typ.project(l, f.name)
				visit(f.typ)
			}
		}
	}
	for _, l := range m.layouts {
		if l.stored {
			visit(l)
		}
	}
}

// A root supplied by a caller predates this call. In particular growth of
// an input slice cannot reuse its backing store. These are preconditions,
// so every translated call also has to establish them.
func (l *layout) live(name string) string {
	switch l.rule {
	case HeaderCopy:
		name += ".go_base"
	case BitCopy:
		if l.elem == nil {
			return ""
		}
	case RecordCopy:
		var cond string
		for _, f := range l.fields {
			cond = conjunction(cond, f.typ.live(name+"."+f.name))
		}
		return cond
	default:
		return ""
	}
	return fmt.Sprintf("(%s <> None -> go_root_%s (go_deref %s) < go_h.go_next)", name, l.elem.name, name)
}
