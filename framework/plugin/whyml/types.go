package whyml

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"
)

func isInteger(typ types.Type) bool {
	b, ok := typ.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isBool(typ types.Type) bool {
	b, ok := typ.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func sliceElem(typ types.Type) (types.Type, bool) {
	s, ok := typ.Underlying().(*types.Slice)
	if !ok {
		return nil, false
	}
	return s.Elem(), true
}

// CopyRule describes the value crossing an assignment, argument or result
// boundary. All four representations are immutable WhyML values. In particular
// an array is a persistent map: updating a copy never mutates the original,
// even for arrays nested in other arrays or records. Only addresses are shared.
type CopyRule uint8

const (
	BitCopy CopyRule = iota
	RecordCopy
	ArrayCopy
	HeaderCopy
)

type layout struct {
	name   string
	rule   CopyRule
	elem   *layout // pointer target, array element, or slice backing array
	fields []field
	// Only types used as locations need a heap partition. Parents are the
	// ways of reaching this type inside an addressable aggregate.
	stored, allocated bool
	parents           []projection
	sliceOps          sliceOps
}

type field struct {
	name string
	typ  *layout
}

type projection struct {
	parent *layout
	field  string // empty for an indexed element
}

func (p projection) constructor() string {
	if p.field != "" {
		return "Field_" + p.field
	}
	return "Index_" + p.parent.name
}

func (l *layout) address() string { return "go_addr_" + l.name }
func (l *layout) why() string {
	switch l.rule {
	case RecordCopy:
		return "go_record_" + l.name
	case ArrayCopy:
		return "(M.map int " + l.elem.why() + ")"
	case HeaderCopy:
		return "(go_slice " + l.elem.address() + ")"
	default:
		if l.elem != nil {
			return "(option " + l.elem.address() + ")"
		}
		return l.name
	}
}

func (l *layout) project(parent *layout, field string) string {
	p := projection{parent, field}
	l.stored, parent.stored = true, true
	for _, q := range l.parents {
		if p == q {
			return p.constructor()
		}
	}
	l.parents = append(l.parents, p)
	return p.constructor()
}

type memory struct {
	specCells                         map[types.Object]bool
	equalities                        []equalityDecl
	types                             map[types.Type]*layout
	layouts                           []*layout
	vectors                           map[*layout]*layout
	heap                              map[*types.Func]bool
	slices, permutation, frames, blit bool
}

func (t *translator) newLayout(name string, rule CopyRule) *layout {
	l := &layout{name: t.freshGlobal("go_" + name), rule: rule}
	l.name = strings.TrimPrefix(l.name, "go_")
	t.mem.layouts = append(t.mem.layouts, l)
	return l
}

// The length of a Go array is static. A slice backing store and every [N]T
// use the same map representation so &a[i] and &a[:][i] have the same path.
func (t *translator) vector(elem *layout) *layout {
	if l := t.mem.vectors[elem]; l != nil {
		return l
	}
	l := t.newLayout("array_"+elem.name, ArrayCopy)
	l.elem = elem
	t.mem.vectors[elem] = l
	return l
}

func (t *translator) layout(typ types.Type, at ast.Node) *layout {
	if l := t.mem.types[typ]; l != nil {
		return l
	}
	// Check the complete graph before registering any part of it. An
	// unsupported function must not leave a half-built record in the module.
	seen := map[types.Type]bool{}
	var check func(types.Type)
	check = func(ty types.Type) {
		if seen[ty] {
			return
		}
		seen[ty] = true
		switch u := ty.Underlying().(type) {
		case *types.Pointer:
			check(u.Elem())
		case *types.Array:
			check(u.Elem())
		case *types.Slice:
			check(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				check(f.Type())
			}
		default:
			if !isInteger(ty) && !isBool(ty) {
				t.unsupported(at, "type %s is not supported", ty)
			}
		}
	}
	check(typ)
	return t.register(typ)
}

func (t *translator) register(typ types.Type) *layout {
	table := t.mem.types
	if l := table[typ]; l != nil {
		return l
	}
	// go/types may construct distinct objects for identical anonymous types.
	// A named type and its underlying type share their value representation.
	for ty, l := range table {
		if types.Identical(typ.Underlying(), ty.Underlying()) {
			table[typ] = l
			return l
		}
	}
	var l *layout
	switch u := typ.Underlying().(type) {
	case *types.Struct:
		name := "struct"
		if named, ok := types.Unalias(typ).(*types.Named); ok {
			name = "struct_" + lident(named.Obj().Name())
		}
		l = t.newLayout(name, RecordCopy)
		table[typ] = l // break recursion through pointers and slice headers
		for i := range u.NumFields() {
			f := u.Field(i)
			label := fmt.Sprintf("go_%s_%d_%s", l.name, i, lident(f.Name()))
			l.fields = append(l.fields, field{label, t.register(f.Type())})
		}
	case *types.Pointer:
		l = t.newLayout("ptr", BitCopy)
		table[typ] = l
		l.elem = t.register(u.Elem())
		l.elem.stored = true
	case *types.Slice:
		t.mem.slices = true
		l = t.newLayout("slice", HeaderCopy)
		table[typ] = l
		l.elem = t.vector(t.register(u.Elem()))
		l.elem.stored = true
	case *types.Array:
		l = t.vector(t.register(u.Elem()))
	default:
		name := "int"
		if isBool(typ) {
			name = "bool"
		}
		for _, other := range t.mem.layouts {
			if other.rule == BitCopy && other.name == name {
				table[typ] = other
				return other
			}
		}
		l = t.newLayout(name, BitCopy)
	}
	table[typ] = l
	return l
}

func (t *translator) whyType(typ types.Type, at ast.Node) string {
	return t.layout(typ, at).why()
}

func (l *layout) zero() string {
	switch l.rule {
	case ArrayCopy:
		return "(C.const " + l.elem.zero() + ")"
	case HeaderCopy:
		return "(go_nil () : " + l.why() + ")"
	case RecordCopy:
		if len(l.fields) == 0 {
			return "Empty_" + l.name
		}
		var fields []string
		for _, f := range l.fields {
			fields = append(fields, f.name+" = "+f.typ.zero())
		}
		return "{ " + strings.Join(fields, "; ") + " }"
	default:
		if l.elem != nil {
			return "(None : " + l.why() + ")"
		}
		if l.name == "bool" {
			return "false"
		}
		return "0"
	}
}

func (t *translator) zeroValue(typ types.Type, at ast.Node) string {
	return t.layout(typ, at).zero()
}

func intLit(v string) string {
	if strings.HasPrefix(v, "-") {
		return "(" + v + ")"
	}
	return v
}

// Array maps are deliberately total. Equality only observes the Go index
// domain, including for a nested array or an array inside a struct.
func (t *translator) valueEquality(typ types.Type, x, y string, depth int) string {
	switch u := typ.Underlying().(type) {
	case *types.Array:
		i := fmt.Sprintf("go_k%d", depth)
		at := func(v string) string { return "(M.get " + v + " " + i + ")" }
		return fmt.Sprintf("(forall %s:int. 0 <= %s < %d -> %s)", i, i, u.Len(), t.valueEquality(u.Elem(), at(x), at(y), depth+1))
	case *types.Struct:
		l := t.layout(typ, nil)
		var eq string
		for i, f := range l.fields {
			if u.Field(i).Name() == "_" {
				continue
			}
			proj := func(v string) string { return "(" + v + ")." + f.name }
			eq = conjunction(eq, t.valueEquality(u.Field(i).Type(), proj(x), proj(y), depth+1))
		}
		if eq == "" {
			return "true"
		}
		return eq
	}
	return "(" + x + " = " + y + ")"
}

// Program equality has a logical specification because an unbounded
// integer map cannot be compared with WhyML's integer (=) operator.
func (t *translator) equality(typ types.Type, at ast.Node) string {
	for _, eq := range t.mem.equalities {
		if types.Identical(typ, eq.typ) {
			return eq.name
		}
	}
	why := t.whyType(typ, at)
	name := t.freshGlobal("go_equal_value")
	def := fmt.Sprintf("val predicate %s (x y: %s)\n  ensures { result <-> %s }\n", name, why, t.valueEquality(typ, "x", "y", 0))
	t.mem.equalities = append(t.mem.equalities, equalityDecl{typ, name, def})
	return name
}

type equalityDecl struct {
	typ       types.Type
	name, def string
}

// Go permits pointers to distinct zero-size variables to compare equal.
// Address identity alone cannot decide such comparisons, even indirectly
// through array or record equality. Comparisons with nil are unambiguous.
func ambiguousEquality(ty types.Type) bool {
	switch u := ty.Underlying().(type) {
	case *types.Pointer:
		return types.SizesFor("gc", "amd64").Sizeof(u.Elem()) == 0
	case *types.Array:
		return u.Len() != 0 && ambiguousEquality(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() != "_" && ambiguousEquality(f.Type()) {
				return true
			}
		}
	}
	return false
}
