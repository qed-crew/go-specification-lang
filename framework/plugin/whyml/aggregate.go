package whyml

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/types"
	"strings"
)

// nil is untyped until its assignment, argument, comparison or return context.
func (t *translator) value(e ast.Expr, want types.Type) pexpr {
	if t.info.Types[e].IsNil() {
		return pexpr{s: t.zeroValue(want, e)}
	}
	return t.expr(e)
}

func (t *translator) deref(x pexpr, elem types.Type, at ast.Node) pexpr {
	p := t.apply("go_deref", t.loc(at), x)
	l := t.layout(elem, at)
	if t.fn.reads != nil {
		return pexpr{s: t.checkedLoad(at, l, p.s), call: x.call}
	}
	return pexpr{s: l.load(p.s), call: x.call}
}

func (t *translator) selector(e *ast.SelectorExpr) pexpr {
	if t.fn.reads != nil && t.info.Types[e].Addressable() && t.valueRoot(e) == nil {
		var lines []string
		p := t.place(e, &lines)
		if p.addr != "" {
			return pexpr{s: "(" + strings.Join(lines, " ") + " " + t.checkedLoad(e, t.layout(t.typeOf(e), e), p.addr) + ")", call: true}
		}
	}
	ty, v := t.typeOf(e.X), t.expr(e.X)
	for _, i := range t.selection(e) {
		if ptr, ok := ty.Underlying().(*types.Pointer); ok {
			ty = ptr.Elem()
			v = t.deref(v, ty, e)
		}
		v.s = "(" + v.s + ")." + t.layout(ty, e).fields[i].name
		ty = ty.Underlying().(*types.Struct).Field(i).Type()
	}
	return v
}

func (t *translator) bound(n int64, e *ast.IndexExpr) pexpr {
	return t.apply("go_bound", t.loc(e), pexpr{s: fmt.Sprint(n)}, t.expr(e.Index))
}

func (t *translator) index(e *ast.IndexExpr) pexpr {
	ty := t.typeOf(e.X)
	if _, slice := sliceElem(ty); !slice && t.fn.reads != nil && t.info.Types[e].Addressable() && t.valueRoot(e) == nil {
		// Reading one element of a heap-resident array only needs
		// permission for that element, including through nested records.
		var lines []string
		p := t.place(e, &lines)
		return pexpr{s: "(" + strings.Join(lines, " ") + " " + t.checkedLoad(e, t.layout(t.typeOf(e), e), p.addr) + ")", call: true}
	}
	x := t.expr(e.X)
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		ty = p.Elem()
		x = t.deref(x, ty, e)
	}
	switch a := ty.Underlying().(type) {
	case *types.Array:
		return t.apply("M.get", "", x, t.bound(a.Len(), e))
	case *types.Slice:
		if t.fn.reads != nil {
			l := t.layout(ty, e)
			addr := t.apply(l.elementAddress(), t.loc(e), x, t.expr(e.Index))
			return pexpr{s: t.checkedLoad(e, l.elem.elem, addr.s), call: addr.call}
		}
		return t.apply(t.layout(ty, e).get()+" go_h", t.loc(e), x, t.expr(e.Index))
	default:
		t.unsupported(e, "indexing %s is not supported", ty)
	}
	return pexpr{}
}

func (t *translator) sliceExpr(e *ast.SliceExpr) pexpr {
	var lines []string
	var base string
	ty := t.typeOf(e.X)
	switch a := ty.Underlying().(type) {
	case *types.Slice:
		base = t.expr(e.X).s
	case *types.Array:
		p := t.place(e.X, &lines)
		if p.addr == "" {
			t.unsupported(e, "array has no backing storage")
		}
		base = fmt.Sprintf("(go_header %s %d %d)", p.addr, a.Len(), a.Len())
	case *types.Pointer:
		n := a.Elem().Underlying().(*types.Array).Len()
		base = fmt.Sprintf("(go_header (%s go_deref %s) %d %d)", t.loc(e), t.expr(e.X).s, n, n)
	default:
		t.unsupported(e, "slicing %s is not supported", ty)
	}
	t.layout(t.typeOf(e), e)
	s := t.capture(&lines, "base", base)
	bound := func(x ast.Expr, def string) string {
		if x == nil {
			return def
		}
		return t.capture(&lines, "bound", t.expr(x).s)
	}
	lo, hi, limit := bound(e.Low, "0"), bound(e.High, s+".go_len"), bound(e.Max, s+".go_cap")
	return pexpr{s: fmt.Sprintf("(%s (%s go_reslice %s %s %s %s))", strings.Join(lines, " "), t.loc(e), s, lo, hi, limit), call: true}
}

func (t *translator) sizeOf(e *ast.CallExpr, name string) pexpr {
	x := e.Args[0]
	ty := t.typeOf(x)
	if ptr, ok := ty.Underlying().(*types.Pointer); ok {
		ty = ptr.Elem()
	}
	switch a := ty.Underlying().(type) {
	case *types.Slice:
		v := t.expr(x)
		v.s = "(" + v.s + ").go_" + name
		return v
	case *types.Array:
		// Constant len/cap expressions were folded already. Here Go evaluates
		// the operand (which may contain a call) but never dereferences *[N]T.
		return pexpr{s: fmt.Sprintf("(let _ = %s in %d)", t.expr(x).s, a.Len()), call: true}
	default:
		t.unsupported(e, "%s of %s is not supported", name, ty)
	}
	return pexpr{}
}

func (t *translator) makeSlice(e *ast.CallExpr) pexpr {
	if _, ok := sliceElem(t.typeOf(e)); !ok || len(e.Args) < 2 {
		t.unsupported(e, "make requires a slice")
	}
	vec := t.layout(t.typeOf(e), e).elem
	var lines []string
	n := t.capture(&lines, "size", t.expr(e.Args[1]).s)
	c := n
	if len(e.Args) == 3 {
		c = t.capture(&lines, "cap", t.expr(e.Args[2]).s)
	}
	return pexpr{s: fmt.Sprintf("(%s (%s go_header %s %s %s))", strings.Join(lines, " "), t.loc(e), vec.allocate(vec.zero()), n, c), call: true}
}

func (t *translator) appendSlice(e *ast.CallExpr) pexpr {
	elem, _ := sliceElem(t.typeOf(e))
	l := t.layout(t.typeOf(e), e)
	var lines []string
	s := t.capture(&lines, "dst", t.expr(e.Args[0]).s)
	if len(e.Args) == 1 {
		return pexpr{s: "(" + lines[0] + " " + s + ")", call: true}
	}
	l.sliceOps.append = true
	l.elem.allocated = true
	var src, off, n string
	if e.Ellipsis.IsValid() {
		if _, ok := sliceElem(t.typeOf(e.Args[1])); !ok {
			t.unsupported(e, "append from a string is not supported")
		}
		a := t.capture(&lines, "src", t.expr(e.Args[1]).s)
		src, off, n = l.data("go_h", a), a+".go_off", a+".go_len"
		if t.fn.reads != nil {
			lines = append(lines, t.readInterval(e, l, a, "true"))
		}
	} else {
		src, off, n = l.elem.zero(), "0", fmt.Sprint(len(e.Args)-1)
		for i, x := range e.Args[1:] {
			v := t.capture(&lines, "elem", t.value(x, elem).s)
			src = fmt.Sprintf("(go_put %s %d %s)", src, i, v)
		}
	}
	if t.fn.reads != nil {
		lines = append(lines, t.readInterval(e, l, s, s+".go_len + "+n+" > "+s+".go_cap"))
	}
	return pexpr{s: fmt.Sprintf("(%s (%s go_append_%s go_h %s %s %s %s))", strings.Join(lines, " "), t.loc(e), l.name, s, src, off, n), call: true}
}

func (t *translator) compositeLit(e *ast.CompositeLit) pexpr {
	ty := t.typeOf(e)
	if p, ok := ty.Underlying().(*types.Pointer); ok {
		// An elided &T in []*T{{...}}.
		return t.allocate(p.Elem(), e, t.literal(e, p.Elem()).s)
	}
	return t.literal(e, ty)
}

func (t *translator) literal(e *ast.CompositeLit, ty types.Type) pexpr {
	l := t.layout(ty, e)
	var lines []string
	var value string
	switch u := ty.Underlying().(type) {
	case *types.Struct:
		if len(l.fields) == 0 {
			return pexpr{s: l.zero()}
		}
		fields := make([]string, len(l.fields))
		for i, f := range l.fields {
			fields[i] = f.name + " = " + f.typ.zero()
		}
		for i, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				key := kv.Key.(*ast.Ident).Name
				for j := range u.NumFields() {
					f := u.Field(j)
					if f.Name() == key {
						i = j
						break
					}
				}
				x = kv.Value
			}
			v := t.capture(&lines, "field", t.value(x, u.Field(i).Type()).s)
			if u.Field(i).Name() != "_" {
				fields[i] = l.fields[i].name + " = " + v
			}
		}
		value = "{ " + strings.Join(fields, "; ") + " }"
	case *types.Array, *types.Slice:
		elem := u.(interface{ Elem() types.Type }).Elem()
		vec := l
		if l.rule == HeaderCopy {
			vec = l.elem
		}
		value = vec.zero()
		var index, size int64
		for _, x := range e.Elts {
			if kv, ok := x.(*ast.KeyValueExpr); ok {
				index, _ = constant.Int64Val(t.info.Types[kv.Key].Value)
				x = kv.Value
			}
			v := t.capture(&lines, "elem", t.value(x, elem).s)
			value = fmt.Sprintf("(go_put %s %d %s)", value, index, v)
			index++
			size = max(size, index)
		}
		if l.rule == HeaderCopy {
			value = fmt.Sprintf("(go_header %s %d %d)", vec.allocate(value), size, size)
		}
	default:
		t.unsupported(e, "literal of %s is not supported", ty)
	}
	if len(lines) > 0 {
		value = "(" + strings.Join(lines, " ") + " " + value + ")"
	}
	return pexpr{s: value, call: len(lines) > 0 || l.rule == HeaderCopy}
}
