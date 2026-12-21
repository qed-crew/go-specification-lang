package memory

// Two fields let the examples distinguish permissions for sibling locations.
type Counters struct{ A, B int }

// Only A may change.
/*@
  requires \valid(p);
  assigns p.A;
*/
func WrongField(p *Counters) { p.B++ }

// The contract rules out changes to pre-existing cells.
/*@
  requires \valid(p);
  assigns \nothing;
*/
func UnexpectedWrite(p *int) { *p = 1 }

// The function reads a cell outside its declared footprint.
/*@
  requires \valid_read(p);
  reads \nothing;
*/
func UnexpectedRead(p *int) int { return *p }

// q could be &p.A. The claim needs a separation hypothesis.
/*@
  requires \valid(p) && \valid(q);
  ensures p.A == \old(p.A);
*/
func MayAlias(p *Counters, q *int) { *q = 0 }

func Unchecked(p *int) int { return *p }

/*@ requires len(s) > 0; */
func PastEnd(s []int) int { return s[len(s)] }

/*@ requires len(s) > 0; */
func BadSlice(s []int) []int { return s[:len(s):0] }

// This helper reads just A and preserves every existing cell.
/*@
  requires \valid_read(p);
  reads p.A;
  assigns \nothing;
*/
func GetA(p *Counters) int { return p.A }

// GetA needs permission to read A. Its caller only allows B.
/*@
  requires \valid_read(p);
  reads p.B;
*/
func WrongReadFrame(p *Counters) int { return GetA(p) }

// A break must respect the loop frame even with no next iteration.
/*@ requires \valid(p); */
func BreakAfterWrite(p *int) {
	/*@ loop assigns \nothing; */
	for {
		*p = 1
		break
	}
}
