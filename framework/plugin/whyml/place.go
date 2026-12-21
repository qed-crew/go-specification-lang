package whyml

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// A place captures the operands of an lvalue, not its contents. In particular
// x, x.f = y, v updates the new x, whereas p, *p = q, v uses the old pointer.
type place struct {
	read  string
	write func(string) string
	addr  string // nonempty for a heap place
}

func (t *translator) heapPlace(typ types.Type, at ast.Node, addr string) place {
	l := t.layout(typ, at)
	return place{read: l.load(addr), addr: addr, write: func(v string) string { return l.store(addr, v) }}
}

func (t *translator) variable(v *varInfo) place {
	if v.cell != nil {
		return place{read: v.cell.load(v.name), addr: v.name, write: func(x string) string { return v.cell.store(v.name, x) }}
	}
	return place{read: v.name, write: func(x string) string { return v.name + " <- " + x + ";" }}
}

func (t *translator) capture(lines *[]string, prefix, value string) string {
	name := t.tmp(prefix)
	*lines = append(*lines, "let "+name+" = "+value+" in")
	return name
}

func (t *translator) indirect(at ast.Node, ptr string, elem types.Type, lines *[]string) place {
	addr := t.capture(lines, "ptr", "("+t.loc(at)+" go_deref "+ptr+")")
	return t.heapPlace(elem, at, addr)
}

func (t *translator) place(e ast.Expr, lines *[]string) place {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		if x.Name == "_" {
			return place{write: func(v string) string { return "let _ = " + v + " in ();" }}
		}
		return t.variable(t.varOf(x))
	case *ast.StarExpr:
		return t.indirect(x, t.expr(x.X).s, t.typeOf(x), lines)
	case *ast.SelectorExpr:
		ty := t.typeOf(x.X)
		var base place
		if _, ok := ty.Underlying().(*types.Pointer); ok {
			base.read = t.expr(x.X).s
		} else {
			base = t.place(x.X, lines)
		}
		for _, i := range t.selection(x) {
			if ptr, ok := ty.Underlying().(*types.Pointer); ok {
				// Promoted selectors may implicitly read an embedded pointer
				// from a different object before reaching the final field.
				if base.addr != "" && t.fn.reads != nil {
					base.read = t.checkedLoad(x, t.layout(ty, x), base.addr)
				}
				ty = ptr.Elem()
				base = t.indirect(x, base.read, ty, lines)
			}
			parent := t.layout(ty, x)
			f := parent.fields[i]
			ty = ty.Underlying().(*types.Struct).Field(i).Type()
			if base.addr != "" {
				ctor := f.typ.project(parent, f.name)
				base = t.heapPlace(ty, x, "("+ctor+" "+base.addr+")")
			} else {
				prev := base
				base = place{read: "(" + prev.read + ")." + f.name, write: func(v string) string {
					return prev.write("{ " + prev.read + " with " + f.name + " = " + v + " }")
				}}
			}
		}
		return base
	case *ast.IndexExpr:
		ty := t.typeOf(x.X)
		if elem, ok := sliceElem(ty); ok {
			l := t.layout(ty, x)
			addr := t.apply(l.elementAddress(), t.loc(x), t.expr(x.X), t.expr(x.Index))
			return t.heapPlace(elem, x, t.capture(lines, "at", addr.s))
		}
		var base place
		if p, ok := ty.Underlying().(*types.Pointer); ok {
			ty = p.Elem()
			base = t.indirect(x, t.expr(x.X).s, ty, lines)
		} else {
			base = t.place(x.X, lines)
		}
		a, ok := ty.Underlying().(*types.Array)
		if !ok {
			t.unsupported(x, "cannot assign to index of %s", ty)
		}
		idx := t.capture(lines, "idx", t.bound(a.Len(), x).s)
		if base.addr != "" {
			parent := t.layout(ty, x)
			ctor := parent.elem.project(parent, "")
			return t.heapPlace(a.Elem(), x, "("+ctor+" "+base.addr+" "+idx+")")
		}
		return place{read: "(M.get " + base.read + " " + idx + ")", write: func(v string) string {
			return base.write("(go_put " + base.read + " " + idx + " " + v + ")")
		}}
	}
	t.unsupported(e, "unsupported location %s", types.ExprString(e))
	return place{}
}

func (t *translator) address(e ast.Expr) pexpr {
	if lit, ok := ast.Unparen(e).(*ast.CompositeLit); ok {
		return t.allocate(t.typeOf(lit), lit, t.compositeLit(lit).s)
	}
	var lines []string
	p := t.place(e, &lines)
	if p.addr == "" {
		t.unsupported(e, "location has no storage")
	}
	return pexpr{s: "(" + strings.TrimSpace(strings.Join(lines, " ")+" Some "+p.addr) + ")", call: len(lines) > 0}
}

func (t *translator) allocate(typ types.Type, at ast.Node, value string) pexpr {
	return pexpr{s: "(Some " + t.layout(typ, at).allocate(value) + ")", call: true}
}

func (t *translator) selection(e *ast.SelectorExpr) []int {
	s := t.info.Selections[e]
	if s == nil || s.Kind() != types.FieldVal {
		t.unsupported(e, "only field selection is supported")
	}
	return s.Index()
}

// Find the root copied by a value update. Stop at indirections: writing
// s[i] or p.f changes storage, not the slice header or pointer variable.
func (t *translator) valueRoot(e ast.Expr) types.Object {
	switch e := ast.Unparen(e).(type) {
	case *ast.Ident:
		return t.info.Uses[e]
	case *ast.IndexExpr:
		if _, ok := t.typeOf(e.X).Underlying().(*types.Array); ok {
			return t.valueRoot(e.X)
		}
	case *ast.SelectorExpr:
		if sel := t.info.Selections[e]; sel != nil && !sel.Indirect() {
			return t.valueRoot(e.X)
		}
	}
	return nil
}

// Conservatively promote every addressable root whose identity is observed.
// No escape analysis is required, including for pointers returned from calls.
func (t *translator) storage(body *ast.BlockStmt) (assigned, promoted map[types.Object]bool) {
	assigned, promoted = map[types.Object]bool{}, map[types.Object]bool{}
	mark := func(e ast.Expr, set map[types.Object]bool) {
		if e != nil {
			if obj := t.valueRoot(e); obj != nil {
				set[obj] = true
			}
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				mark(l, assigned)
			}
		case *ast.IncDecStmt:
			mark(n.X, assigned)
		case *ast.RangeStmt:
			if n.Tok == token.ASSIGN {
				mark(n.Key, assigned)
				mark(n.Value, assigned)
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				mark(n.X, promoted)
			}
		case *ast.SliceExpr:
			if _, ok := t.typeOf(n.X).Underlying().(*types.Array); ok {
				mark(n.X, promoted)
			}
		case *ast.FuncLit:
			t.unsupported(n, "function literals are not supported")
		}
		return true
	})
	return
}

func (v *varInfo) bind(value string) string {
	kw := "let"
	if v.cell != nil {
		value = v.cell.allocate(value)
		if v.perIteration {
			kw = "let ref"
		}
	} else if v.mutable {
		kw = "let ref"
	}
	return fmt.Sprintf("%s %s = %s in", kw, v.name, value)
}
