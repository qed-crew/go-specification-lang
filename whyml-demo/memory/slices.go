package memory

type Cell struct{ Value int }

// A pointer into a subslice still addresses the same field after the
// containing array is overwritten.
/*@ ensures \result == 7; */
func Interior() int {
	a := [3]Cell{}
	s := a[1:3]
	p := &s[0].Value
	q := &a[1].Value
	if p != q {
		panic("different field addresses")
	}
	/*@ assert p == q; */
	a = [3]Cell{{}, {Value: 1}}
	*p = 7
	return a[1].Value
}

// An in-capacity append writes into the old storage. The full slice
// expression then removes spare capacity, forcing a fresh allocation.
/*@ ensures \result == 8; */
func Grow() int {
	a := make([]int, 1, 2)
	s := append(a, 8)
	/*@ assert len(a) == 1 && len(s) == 2 && s[1] == 8; */
	q := append(s[:1:1], 3)
	/*@ assert cap(q) >= 2 && \separated(s, q); */
	q[1] = 4
	return a[:2][1]
}

// copy reads the pre-state of the source, including for overlapping views.
/*@ ensures \result == 2; */
func Overlap() int {
	a := []int{1, 2, 3}
	n := copy(a[1:], a)
	/*@ assert n == 2 && a[1] == 1 && a[2] == 2; */
	return a[n]
}

// Only the selected element may change.
/*@
  requires 0 <= i < len(s);
  assigns s[i];
  ensures s[i] == 0;
  ensures \forall integer k; 0 <= k < len(s) && k != i ==> s[k] == \old(s[k]);
*/
func ZeroAt(s []int, i int) { s[i] = 0 }

// Frame ranges include both endpoints.
/*@
  requires 2 <= len(s);
  assigns s[0 .. 1];
  ensures s[0] == 1 && s[1] == 2;
*/
func Prefix(s []int) { s[0], s[1] = 1, 2 }
