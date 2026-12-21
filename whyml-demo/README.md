# Verify Go memory with WhyML

The `whyml` plugin translates one annotated Go file into a [WhyML](https://www.why3.org/)
module. The examples include the generated `.mlw` files so you can also open
them in the Why3 IDE. The proof tests use Why3 1.8 with Z3 and CVC5.

## Try a frame condition

In [memory/frames.go](memory/frames.go), `MoveRight` promises to change only
`X`. Its caller can use that promise to prove that `Y` stays the same.

```go
type Point struct{ X, Y int }

/*@
  requires \valid(p);
  assigns p.X;
  ensures p.X == \old(p.X) + 1;
*/
func MoveRight(p *Point) { p.X++ }

/*@
  requires \valid(p);
  ensures p.Y == \old(p.Y);
*/
func KeepY(p *Point) { MoveRight(p) }
```

From the repository root, build the plugin and prove the file. If you have
just installed the solvers, run `why3 config detect` first.

```sh
cd framework
make build
./build/framework file --plugin whyml \
  --plugin-config 'whyml:prove:true;timeout:5' \
  ../whyml-demo/memory/frames.go
```

Try the same command with `../whyml-demo/memory/invalid.go`. In `WrongField`
the body changes `B` while the frame permits changes only to `A`. Look for an
unproved `assigns` goal at the annotation. An unproved goal can also mean
that the solver needs a stronger invariant or more time.

## Examples

| Source | What the proof checks |
| --- | --- |
| [memory/values.go](memory/values.go) | Array copies across assignments, parameters, results and range loops. A copied record owns its array value and shares the storage of its slice. |
| [memory/pointers.go](memory/pointers.go) | Recursive records, interior pointers in slices, out-parameters, parallel assignment, nil and allocated empty slices. |
| [memory/frames.go](memory/frames.go) | Field preservation across calls, separation, fresh results, loop frames, and read permissions for a subslice passed to a helper. |
| [memory/slices.go](memory/slices.go) | Pointers into an overwritten array, append with and without reallocation, overlapping copy, quantified postconditions and range frames. |
| [memory/invalid.go](memory/invalid.go) | Intentional failures for frames, possible aliasing, nil dereference, indexing and full slicing. |
| [sort/insertion_sort.go](sort/insertion_sort.go) | Sortedness and permutation of the original slice, using the same heap as the other examples. |
| [success/control_flow.go](success/control_flow.go) | Loops, labels, switch, multiple results and entry values. |
| [failure/failures.go](failure/failures.go) | Intentional failures for arithmetic, assertions, contracts and invariants. |

## Writing annotations

Write GOSL in `/*@ ... */` comments. Use `requires` and `ensures` before a
function, `assert` in its body, and `loop invariant`, `loop assigns` and
`loop variant` before a loop. Results are available as `\result`, `\result_N`
or their Go names. Contract parameters denote the values passed by the
caller. Their pointees and backing storage can change.

| Form | Meaning |
| --- | --- |
| `assigns *p, q.X;` or `writes *p, q.X;` | Only these locations in pre-existing storage may differ on return. A whole record includes its fields. |
| `assigns s;`, `assigns s[i];`, `assigns s[lo..hi];` | Allow the visible elements, one element, or an inclusive range of the entry slice or an addressable array. Use `*p` for the header itself when `p` points to a slice. |
| `assigns \nothing;` | Preserve all pre-existing storage. Fresh allocations are allowed. A temporary change restored on exit satisfies this frame. |
| `loop assigns *p, i;` | Allow changes to the pointee and the local counter relative to loop entry. |
| `reads p.X, s[0..n-1];` | Check heap reads as they occur, including discarded reads, `copy`, `append` and calls with declared read frames. |
| `\old(*p)`, `\old(s[i])` | Read a value in the function entry state. In a postcondition, `*p` and `s[i]` use the return state. |
| `\valid(p)`, `\valid_read(p)`, `\initialized(p)` | A non-nil pointer or slice with a valid access path. Go initializes all allocated memory. For an element, use `\valid(&s[i])`. |
| `\separated(p, q)` | Distinct same-type pointer addresses, or non-overlapping visible intervals for slices of the same type. |
| `\fresh(\result, 1)` | The result points into storage allocated since entry. For a slice the second argument counts elements in the visible view. |
| `len(s)`, `\length(s)`, `cap(s)` | Length and capacity in elements. Use `nil` or `\null` to test for nil. |

Combine locations in a single clause of each kind. An omitted `reads` clause
allows all reads. A function with an explicit read frame needs an explicit
read frame on each memory-using callee. Without `assigns`, the plugin checks
an inferred frame for direct writes through stable parameters. More complex
effects, including loops and calls, may leave the entire heap writable.
Use an explicit frame when a caller needs a stronger guarantee.

The plugin also supports `logic`, `predicate` and `lemma` declarations over
`integer` and `boolean`. The built-ins `permutation(a,b)`,
`permutation_range(a,b,l,u)` and `exchange(a,b,i,j)` use Why3's array
predicates over logical snapshots of visible slice elements.

## How the model works

- **Values.** Structs are immutable records. Fixed arrays use immutable Why3
  maps with Go's static length. An update creates a new value along the
  affected path, so nested arrays copy by value. Array equality compares
  only indices in bounds. A range over an array value takes one snapshot.
- **Identity.** Each memory-using function receives the same heap reference
  along a call chain. The heap has a monotonically increasing allocation
  counter and typed maps. Taking a local's address or slicing an array gives
  its storage an identity. A pointer is an optional typed address with field
  and index projections. Storing through an interior pointer updates its
  containing object. Unaddressed mutable locals can use WhyML refs.
- **Slices.** A header contains an optional backing address, offset, length
  and capacity. Reslicing preserves identity. A full slice can restrict
  capacity. `copy` reads a snapshot for overlap. `append` reuses spare
  capacity or allocates fresh storage with an unspecified capacity at least
  as large as the result. Nil slices have zero length and capacity.
- **Frames.** The generated postcondition restores the allowed locations to
  their entry values in a logical copy of the final heap, then compares every
  pre-existing root. This checks unmentioned siblings and aliases. Loop
  frames use a loop-entry snapshot. Read checks use the actual address at
  the load and permit storage allocated since entry.
- **Proof obligations.** Go operations generate checks for nil dereference,
  index bounds, slice limits, allocation sizes, division by zero and explicit
  panic. The model uses Why3's map theory and contracts for map updates,
  equality and the logical permutation view. Generated allocation, slice and
  swap implementations have their own verification conditions.

Calls are evaluated left to right. Parallel assignment captures operands
before performing stores from left to right. Go leaves some reads relative
to calls unspecified. The translation selects left-to-right evaluation and
warns for some such expressions. Range loops get a decreasing variant.
Loops without variants and recursive functions allow divergence.

## Limits

The model is sequential and covers integers, booleans, structs, fixed
arrays, pointers and slices in a single type-checked Go file. Integers are
unbounded. Conversions do not truncate and proofs do not cover machine
overflow. Division truncates toward zero. Pointer comparisons involving
distinct zero-size variables are implementation-dependent and rejected.
The plugin does not model Go maps, strings, interfaces, methods, closures,
package-level mutable state, concurrency, `unsafe`, or garbage collection.
Named behaviors and arbitrary memory sets are outside this subset. Provide
bounds and validity hypotheses for memory expressions in specifications.

## Running and regenerating the examples

From `framework/`, regenerate the modules and run the regression tests.

```sh
for f in ../whyml-demo/*/*.go; do
  ./build/framework file --plugin whyml "$f"
done
go test -count=1 ./plugin/whyml
```

`TestDemoModulesUpToDate` compares the generated files byte for byte.
`TestWhyMLDemos` runs when Why3 is installed and checks the expected
unproved goals against Go source lines. To prove a generated file directly,
run `why3 prove -P z3 -a split_vc ../whyml-demo/memory/frames.mlw`.

| Plugin option | Default | Effect |
| --- | --- | --- |
| `output` | Next to input | Generated `.mlw` file |
| `prove` | `false` | Run Why3 after translation |
| `provers` | `z3,cvc5` | Accept a goal proved by any listed prover |
| `timeout` | `10` | Seconds per goal per prover |
| `why3` | `why3` | Why3 executable |
