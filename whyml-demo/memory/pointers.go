package memory

type Node struct {
	Next *Node
	N    int
}

// Writes through the slice and the recursive record reach the same cell.
/*@ ensures \result == 6; */
func Linked() int {
	head := &Node{N: 4}
	tail := new(Node)
	tail.Next = head
	refs := []*int{&tail.Next.N}
	*refs[0] += 2
	return head.N
}

// A named result is a local. Its address can be passed to another function.
/*@ ensures \result == x + 1; */
func Incremented(x int) (out int) {
	out = x
	Increment(&out)
	return
}

// An in-body assertion can compare against the function entry heap.
/*@
  requires p != \null;
  reads *p;
  assigns *p;
  ensures *p == \old(*p) + 1;
*/
func Increment(p *int) {
	*p++
	/*@ assert *p == \old(*p) + 1; */
}

// Both left-hand addresses are fixed before either assignment takes place.
/*@ ensures \result == 7; */
func Redirect() int {
	x, y := 1, 2
	p := &x
	p, *p = &y, 7
	/*@ assert p == &y && x == 7 && *p == 2; */
	return x
}

// A nil slice and an allocated, zero-length slice have different identities.
/*@ ensures \result == 2; */
func NilSlice() int {
	var a []int
	b := []int{}
	if a != nil || b == nil {
		return 0
	}
	a = append(a, 2)
	return a[0]
}
