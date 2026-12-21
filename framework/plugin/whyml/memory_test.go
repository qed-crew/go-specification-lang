package whyml

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestMemoryIterationIdentity(t *testing.T) {
	got, ds := translateSource(t, `package p
func Index(a *[3]int) int {
	n := 0
	for i := range *a { n += i }
	return n
}
func Save() *int {
	var p *int
	for i := 0; i < 2; i++ { if i == 0 { p = &i } }
	return p
}
func Last(a [2]int) *int {
	var p *int
	for _, v := range a { p = &v }
	return p
}
`)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	// The range length is constant, so even a nil a is safe here.
	_, index, _ := strings.Cut(got, "let index ")
	index, _, _ = strings.Cut(index, "let save ")
	assertContains(t, index, "let n1 = 3 in")
	if strings.Contains(index, "go_load_array") {
		t.Error("index-only range evaluated *a")
	}
	// The Go 1.22 three-clause loop gets a fresh cell before the post
	// statement. A new range variable is allocated on each iteration.
	assertContains(t, got, "let ref i = (go_alloc_int go_h 0)",
		"i <- (go_alloc_int go_h (go_load_int go_h i));",
		"let v = (go_alloc_int go_h (M.get rng2 i3)) in")
}

func TestMemoryPathsAndCopies(t *testing.T) {
	got, ds := translateSource(t, `package p
type Outer struct { Nest struct { X int } }
func write(p *Outer, q *int) { *q = 0 }
func same(a, b [2][3]int) bool { return a == b }
func spec(x int) int {
	/*@ assert \valid(&x); */
	return x
}
`)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	// External q may be &p.Nest.X, even without any such expression in Go.
	assertContains(t, got, "Field_go_struct_outer_0_nest", "Field_go_struct_0_x",
		"0 <= go_k0 < 2", "0 <= go_k1 < 3",
		"let x1 = (go_alloc_int go_h x) in", "((Some x1) <> None)")
}

func TestMemoryReadIntervals(t *testing.T) {
	got, ds := translateSource(t, `package p
/*@ reads a; assigns \nothing; */
func clone(a []int) []int { return append([]int(nil), a...) }
/*@ reads s; assigns \nothing; */
func clone2(s []int) []int { return clone(s) }
`)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	assertContains(t, got, "[@expl:reads] forall", "[@expl:callee reads]",
		"let candidate = any int", "go_backing go_index", "go_h at GoEntry")
}

func TestMemoryDiagnostics(t *testing.T) {
	for _, test := range []struct{ src, want string }{
		{`func f(p, q *struct{}) bool { return p == q }`, "zero-size"},
		{`/*@ ensures a == b; */
func f(a, b []int) {}`, "slices can only be compared to nil"},
		{`func read(p *int) int { return *p }
/*@ reads *p; */
func f(p *int) int { return read(p) }`, "without a reads clause"},
	} {
		_, ds := translateSource(t, "package p\n"+test.src)
		if len(ds) != 1 || !ds[0].Pos.IsValid() || !strings.Contains(ds[0].Message, test.want) {
			t.Errorf("%s: expected located %q, got %+v", test.src, test.want, ds)
		}
	}
}

func TestInvalidGoSliceComparison(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	path := filepath.Join(dir, "bad.go")
	const src = "package p\nfunc eq(a, b []int) bool { return a == b }"
	if err := os.WriteFile(path, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	_, err := Translate(parseAndBind(t, path), Options{})
	if err == nil || !strings.Contains(err.Error(), "bad.go:2:") || !strings.Contains(err.Error(), "nil") {
		t.Fatalf("expected a located slice comparison error, got %v", err)
	}
}

func TestMemoryArrayFrameAndEmbeddedPointer(t *testing.T) {
	got, ds := translateSource(t, `package p
/*@ requires \valid(a); reads a[0..1]; assigns a[1..2]; */
func shift(a *[3]int) { a[2] = a[0] }
type Inner struct{ X int }
type Outer struct{ *Inner }
/*@ requires \valid(p) && \valid(p.Inner); reads p.Inner, p.X; */
func embedded(p *Outer) int { return p.X }
`)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	assertContains(t, got, "(go_header (go_deref a) 3 3)", "go_blit (go_data_slice go_post", "Index_array_int go_backing go_index")
	// The array load reads a single element. The selector first reads the
	// embedded pointer, then the pointee's field.
	if n := strings.Count(got, "[@expl:reads]"); n != 3 {
		t.Fatalf("got %d read checks, want 3", n)
	}
}

func TestMemoryLoopFrameBeforeReturn(t *testing.T) {
	got, ds := translateSource(t, `package p
/*@ requires \valid(p); */
func f(p *int) int {
	/*@ loop assigns \nothing; */
	for { *p = 1; return *p }
}
`)
	if len(ds) != 0 {
		t.Fatal(ds)
	}
	// The return bypasses the invariant check on the back edge.
	check := strings.LastIndex(got, "[@expl:loop assigns]")
	if check < strings.LastIndex(got, "go_h <- go_store_int") || check >= strings.LastIndex(got, "(return ") {
		t.Fatal("loop frame was not checked after the write and before returning")
	}
}
