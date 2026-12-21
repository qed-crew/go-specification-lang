package whyml

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"

	specir "gpma/framework/gosl/ir"
)

func (c *specCtx) entryHeap() string {
	if c.assertion {
		return "(go_h at GoEntry)"
	}
	return "(old go_h)"
}

func conjunction(left, right string) string {
	if left == "" {
		return right
	}
	if right == "" {
		return left
	}
	return "(" + left + " /\\ " + right + ")"
}

func (t *translator) specPointer(v sval, e specir.Expr) string {
	if v.kind == sGo {
		switch v.goTyp.Underlying().(type) {
		case *types.Pointer:
			return v.s
		case *types.Slice:
			return "(" + v.s + ").go_base"
		}
	}
	t.specErr(e, "expected a pointer or slice")
	return ""
}

func (t *translator) specDeref(x sval, e specir.Expr) sval {
	if x.kind == sGo {
		if p, ok := x.goTyp.Underlying().(*types.Pointer); ok {
			a := "(go_deref " + x.s + ")"
			return sval{kind: sGo, goTyp: p.Elem(), s: t.layout(p.Elem(), nil).load(a), addr: a, guard: conjunction(x.guard, x.s+" <> None")}
		}
	}
	t.specErr(e, "expected a pointer in %s", specir.Format(e))
	return sval{}
}

func (t *translator) specSelector(e *specir.ExprSelector, c *specCtx) sval {
	x := t.term(e.Expr, c)
	if x.kind != sGo {
		t.specErr(e, "expected a record")
	}
	var pkg *types.Package
	if t.fn != nil {
		pkg = t.fn.decl.obj.Pkg()
	}
	obj, path, _ := types.LookupFieldOrMethod(x.goTyp, true, pkg, e.Field)
	if _, ok := obj.(*types.Var); !ok {
		t.specErr(e, "unknown field %s", e.Field)
	}
	for _, i := range path {
		if _, ok := x.goTyp.Underlying().(*types.Pointer); ok {
			x = t.specDeref(x, e)
		}
		l := t.layout(x.goTyp, nil)
		f := l.fields[i]
		if x.addr != "" {
			x.addr = "(" + f.typ.project(l, f.name) + " " + x.addr + ")"
		}
		x.s = "(" + x.s + ")." + f.name
		x.goTyp = x.goTyp.Underlying().(*types.Struct).Field(i).Type()
	}
	return x
}

func (t *translator) specIndex(e *specir.ExprIndex, c *specCtx) sval {
	x := t.term(e.Base, c)
	if x.kind != sGo {
		t.specErr(e, "expected an array or slice")
	}
	if _, ok := x.goTyp.Underlying().(*types.Pointer); ok {
		x = t.specDeref(x, e)
	}
	i := t.asInt(t.term(e.Index, c), e.Index)
	l := t.layout(x.goTyp, nil)
	v := sval{kind: sGo}
	var n string
	switch u := x.goTyp.Underlying().(type) {
	case *types.Array:
		v.goTyp = u.Elem()
		n = fmt.Sprint(u.Len())
		v.s = "(M.get " + x.s + " " + i + ")"
		if x.addr != "" {
			v.addr = "(" + l.elem.project(l, "") + " " + x.addr + " " + i + ")"
		}
	case *types.Slice:
		v.goTyp = u.Elem()
		n = "(" + x.s + ").go_len"
		h := "go_h"
		if x.snapshot {
			h = c.entryHeap()
		}
		v.s = "(" + l.get() + " " + h + " " + x.s + " " + i + ")"
		v.addr = "(" + l.elementAddress() + " " + x.s + " " + i + ")"
	default:
		t.specErr(e, "indexing requires an array or slice")
	}
	v.guard = conjunction(x.guard, "0 <= "+i+" < "+n)
	return v
}

// There is no free or uninitialised Go storage. For pointers, all three
// validity predicates therefore coincide. Slice separation compares visible
// intervals (two disjoint views can share one backing array).
func (t *translator) memoryCall(e *specir.ExprCall, c *specCtx) (sval, bool) {
	switch e.Name {
	case "len", "cap", `\length`, `\valid`, `\valid_read`, `\initialized`, `\separated`, `\fresh`:
	default:
		return sval{}, false
	}
	prop := func(p string) sval { return sval{kind: sProp, s: "(" + p + ")"} }
	var args []sval
	for _, arg := range e.Args {
		args = append(args, t.term(arg, c))
	}
	if len(args) == 0 || args[0].kind != sGo {
		t.specErr(e, "%s requires a Go value", e.Name)
	}
	x := args[0]
	switch e.Name {
	case "len", "cap", `\length`:
		ty := x.goTyp
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem()
		}
		if a, ok := ty.Underlying().(*types.Array); ok {
			return sval{s: fmt.Sprint(a.Len()), kind: sInt}, true
		}
		if _, ok := sliceElem(ty); !ok || len(args) != 1 {
			t.specErr(e, "%s expects an array or slice", e.Name)
		}
		f := "go_len"
		if e.Name == "cap" {
			f = "go_cap"
		}
		return sval{s: "(" + x.s + ")." + f, kind: sInt}, true
	case `\valid`, `\valid_read`, `\initialized`:
		return prop(conjunction(x.guard, t.specPointer(x, e)+" <> None")), true
	case `\fresh`:
		if !c.post || len(args) != 2 {
			t.specErr(e, "fresh requires a postcondition")
		}
		p := t.specPointer(x, e)
		size := t.asInt(args[1], e.Args[1])
		n := "1"
		if _, ok := sliceElem(x.goTyp); ok {
			n = "(" + x.s + ").go_len"
		}
		root := t.layout(x.goTyp, nil).elem.name
		return prop(fmt.Sprintf("%s <> None /\\ 0 <= %s <= %s /\\ (old go_h).go_next <= go_root_%s (go_deref %s) < go_h.go_next", p, size, n, root, p)), true
	case `\separated`:
		var pairs []string
		for i, a := range args {
			for _, b := range args[:i] {
				if a.kind != sGo || b.kind != sGo || !types.Identical(a.goTyp, b.goTyp) {
					t.specErr(e, "separation requires pointers or slices of the same type")
				}
				p := t.specPointer(a, e) + " <> " + t.specPointer(b, e)
				if _, ok := sliceElem(a.goTyp); ok {
					p += fmt.Sprintf(` \/ %[1]s.go_len = 0 \/ %[2]s.go_len = 0 \/ %[1]s.go_off + %[1]s.go_len <= %[2]s.go_off \/ %[2]s.go_off + %[2]s.go_len <= %[1]s.go_off`, a.s, b.s)
				}
				pairs = append(pairs, "("+p+")")
			}
		}
		return prop(strings.Join(pairs, " /\\ ")), true
	}
	return sval{}, false
}

// An address in an assertion also observes identity. Resolve its root in
// the Go scope at the annotation, not by spelling across the entire file.
func (t *translator) annotationAddresses(fd *ast.FuncDecl) bool {
	if t.astData.Spec == nil {
		return false
	}
	file := t.fset.File(fd.Pos())
	scope := t.info.Scopes[fd.Type]
	found := false
	visit := func(np specir.NamedPredicate) {
		if np.Span.Start < file.Offset(fd.Body.Pos()) || np.Span.Start > file.Offset(fd.Body.End()) {
			return
		}
		specir.Walk(np.Expr, func(e specir.Expr) bool {
			u, ok := e.(*specir.ExprUnary)
			if !ok || u.Op != specir.UnaryAddr {
				return true
			}
			pos := file.Pos(np.Span.Start)
			for base := u.Expr; ; {
				switch x := base.(type) {
				case *specir.ExprSelector:
					base = x.Expr
				case *specir.ExprIndex:
					base = x.Base
				case *specir.ExprVar:
					if inner := scope.Innermost(pos); inner != nil {
						_, obj := inner.LookupParent(x.Name, pos)
						if v, ok := obj.(*types.Var); ok {
							_, ptr := v.Type().Underlying().(*types.Pointer)
							_, slice := sliceElem(v.Type())
							if base == u.Expr || (!ptr && !slice) {
								t.mem.specCells[v] = true
								found = true
							}
						}
					}
					return true
				default:
					return true
				}
			}
		})
	}
	for _, a := range t.astData.Spec.Asserts {
		visit(a.Assertion)
	}
	for _, loop := range t.astData.Spec.LoopSpecs {
		for _, inv := range loop.Invariants {
			visit(inv)
		}
	}
	return found
}
