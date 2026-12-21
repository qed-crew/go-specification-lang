package memory

// Arrays cross argument and result boundaries by value.
/*@ ensures \result[0] == 9; ensures \result[1] == a[1]; */
func ChangeCopy(a [2]int) [2]int {
	a[0] = 9
	return a
}

/*@ ensures \result == 12; */
func ValueCopies() int {
	a := [2]int{1, 2}
	b := a
	b[0] = 3
	c := ChangeCopy(b)
	/*@ assert a[0] == 1 && b[0] == 3 && c[0] == 9; */
	return a[0] + c[0] + c[1]
}

type Packet struct {
	Grid [2][2]int
	Data []int
}

// The grid is a value, but copying Data shares the backing array.
/*@ ensures \result == 10; */
func MixedCopy() int {
	a := Packet{Grid: [2][2]int{{1, 2}}, Data: []int{3}}
	b := a
	b.Grid[0][0] = 4
	b.Data[0] = 9
	/*@ assert a.Grid[0][0] == 1 && a.Data[0] == 9; */
	return a.Grid[0][0] + a.Data[0]
}

// The range expression is evaluated once, before the first iteration.
/*@ ensures \result == 3; */
func RangeSnapshot() int {
	a := [2]int{1, 2}
	sum := 0
	/*@ loop invariant sum == (i == 0 ? 0 : (i == 1 ? 1 : 3)); */
	for i, v := range a {
		a[1] = 99
		sum += v
		_ = i
	}
	return sum
}
