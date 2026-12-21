package memory

type Point struct{ X, Y int }

// The caller can rely on Y being unchanged even though only X is mentioned.
/*@
  requires \valid(p);
  assigns p.X;
  ensures p.X == \old(p.X) + 1;
*/
func MoveRight(p *Point) { p.X++ }

// Use the frame from MoveRight to prove that Y is preserved.
/*@
  requires \valid(p);
  ensures p.Y == \old(p.Y);
*/
func KeepY(p *Point) { MoveRight(p) }

// Source and destination can be interior pointers.
/*@
  requires \valid(dst) && \valid_read(src);
  requires \separated(dst, src);
  reads *src;
  writes *dst;
  ensures *dst == \old(*src);
  ensures *src == \old(*src);
*/
func Store(dst, src *int) { *dst = *src }

// Allocation is allowed. No storage that existed on entry may change.
/*@
  assigns \nothing;
  ensures \fresh(\result, 1);
  ensures \initialized(\result);
  ensures *\result == value;
*/
func Box(value int) *int { return &value }

// The loop frame permits updates to its counter and the pointee.
/*@
  requires \valid(p);
  assigns *p;
  ensures *p == 0;
*/
func Clear(p *int) {
	/*@
	  loop invariant 0 <= i <= 2;
	  loop invariant i > 0 ==> *p == 0;
	  loop assigns *p, i;
	  loop variant 2 - i;
	*/
	for i := 0; i < 2; i++ {
		*p = 0
	}
}

// copy reads exactly the source interval. The destination is fresh.
/*@
  reads s;
  assigns \nothing;
  ensures \fresh(\result, len(s));
  ensures len(\result) == len(s);
  ensures \forall integer i; 0 <= i < len(s) ==> \result[i] == \old(s[i]);
*/
func Clone(s []int) []int {
	d := make([]int, len(s))
	copy(d, s)
	return d
}

// The caller must cover Clone's reads, even when it passes a subslice.
/*@
  requires 0 < len(a);
  reads a[1..len(a)-1];
  assigns \nothing;
  ensures len(\result) == len(a) - 1;
*/
func CloneTail(a []int) []int { return Clone(a[1:]) }
