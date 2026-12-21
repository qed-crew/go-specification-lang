package whyml

import (
	"fmt"
	"go/ast"
	"go/types"
	"sort"
	"strings"

	specir "gpma/framework/gosl/ir"
)

// A footprint is evaluated in the entry state. A path identifies a single
// typed cell. A slice interval denotes the cells [lo,hi) of the entry view.
type footprint struct {
	cell         *layout
	addr, guard  string
	slice        *layout
	base, lo, hi string
}

type frame struct {
	locations []footprint
	locals    map[string]bool
	span      specir.Span
}

func (t *translator) frame(set specir.LocationSet, scope *scope) *frame {
	if !set.Specified && set.Kind == specir.LocSetNothing {
		return nil
	}
	f := &frame{locals: map[string]bool{}, span: set.Span}
	c := &specCtx{scope: scope}
	terms := set.Terms
	if len(terms) == 0 {
		for _, name := range set.Vars {
			terms = append(terms, &specir.ExprVar{Name: name})
		}
	}
	for _, e := range terms {
		if id, ok := e.(*specir.ExprVar); ok {
			if v := scope.lookup(id.Name); v != nil {
				f.locals[v.name] = true
			}
		}
		if ix, ok := e.(*specir.ExprIndex); ok {
			if r, ok := ix.Index.(*specir.ExprCall); ok && r.Name == `\range` {
				x := t.frameView(t.term(ix.Base, c), e)
				lo, hi := "0", "("+x.s+").go_len"
				if r.Args[0] != nil {
					lo = t.asInt(t.term(r.Args[0], c), r.Args[0])
				}
				if r.Args[1] != nil {
					hi = "(" + t.asInt(t.term(r.Args[1], c), r.Args[1]) + " + 1)"
				}
				f.locations = append(f.locations, t.interval(x, lo, hi))
				continue
			}
		}
		v := t.term(e, c)
		if v.kind != sGo {
			t.specErr(e, "expected a location in frame")
		}
		if v.addr == "" {
			switch v.goTyp.Underlying().(type) {
			case *types.Pointer:
				v = t.specDeref(v, e)
			case *types.Slice:
				f.locations = append(f.locations, t.interval(v, "0", "("+v.s+").go_len"))
				continue
			default:
				if _, ok := e.(*specir.ExprVar); ok {
					continue
				} // by-value local
				t.specErr(e, "frame location has no address")
			}
		}
		f.locations = append(f.locations, footprint{cell: t.layout(v.goTyp, nil), addr: v.addr, guard: v.guard})
	}
	return f
}

// A range over an addressable array is a view of that array's existing
// storage. This also handles a pointer to an array or an array field.
func (t *translator) frameView(x sval, at specir.Expr) sval {
	if x.kind == sGo {
		if _, ok := x.goTyp.Underlying().(*types.Pointer); ok {
			x = t.specDeref(x, at)
		}
		switch u := x.goTyp.Underlying().(type) {
		case *types.Slice:
			return x
		case *types.Array:
			if x.addr != "" {
				return sval{kind: sGo, goTyp: types.NewSlice(u.Elem()), guard: x.guard,
					s: fmt.Sprintf("(go_header %s %d %d)", x.addr, u.Len(), u.Len())}
			}
		}
	}
	t.specErr(at, "frame ranges require a slice or an array in addressable storage")
	return sval{}
}

func (t *translator) interval(s sval, lo, hi string) footprint {
	l := t.layout(s.goTyp, nil)
	t.mem.blit = true
	guard := fmt.Sprintf("0 <= %s < %s <= (%s).go_len", lo, hi, s.s)
	return footprint{slice: l, base: s.s, lo: lo, hi: hi, guard: conjunction(s.guard, guard)}
}

// Restore the permitted locations to their entry values, then compare every
// pre-existing root. This checks aliases and nested subobjects without ever
// assuming the frame. Allocations after entry are outside the comparison.
func (t *translator) frameCondition(f *frame, label string) string {
	t.mem.frames = true
	pre := "(old go_h)"
	snapshot := func(x string) string {
		// Contract parameters already denote their entry values.
		if !strings.Contains(x, "go_h") {
			return x
		}
		return "(old (" + x + "))"
	}
	if label != "" {
		snapshot = func(x string) string { return "((" + x + ") at " + label + ")" }
		pre = snapshot("go_h")
	}
	var b strings.Builder
	b.WriteString("let go_post = go_h in ")
	for _, p := range f.locations {
		var restore string
		if p.slice != nil {
			s := snapshot(p.base)
			a := "(go_deref " + s + ".go_base)"
			start := "(" + s + ".go_off + " + snapshot(p.lo) + ")"
			size := "(" + snapshot(p.hi+" - "+p.lo) + ")"
			restore = fmt.Sprintf("go_store_%s go_post %s (go_blit %s %s %s %s %s)", p.slice.elem.name, a, p.slice.data("go_post", s), start, p.slice.data(pre, s), start, size)
		} else {
			a := snapshot(p.addr)
			restore = fmt.Sprintf("go_store_%s go_post %s (go_load_%s %s %s)", p.cell.name, a, p.cell.name, pre, a)
		}
		if p.guard != "" {
			restore = "if " + snapshot(p.guard) + " then " + restore + " else go_post"
		}
		b.WriteString("let go_post = " + restore + " in ")
	}
	return b.String() + "go_preserved " + pre + " go_post"
}

func (m *memory) framePredicate(b *strings.Builder, addrs []*layout) {
	b.WriteString("\npredicate go_preserved (before after: go_heap) =\n  before.go_next <= after.go_next")
	for _, l := range addrs {
		fmt.Fprintf(b, " /\\\n  (forall k:int. k < before.go_next -> M.get before.go_mem_%[1]s k = M.get after.go_mem_%[1]s k)", l.name)
	}
	b.WriteString("\n")
}

// Check reads where they happen. Unlike comparing the final heap, this also
// detects reads whose value is never returned. Fresh cells are always local.
func (t *translator) checkRead(at ast.Node, l *layout, addr string) string {
	if t.fn.reads == nil {
		return ""
	}
	return "assert { " + t.loc(at) + " [@expl:reads] " + t.fn.reads.allows(l, addr) + " }; "
}

// copy reads min(len(src),len(dst)) elements. append reads the original
// prefix only when it must move it to a new backing store.
func (t *translator) readInterval(at ast.Node, l *layout, s, condition string) string {
	addr := "(" + l.elementAddress() + " " + s + " go_i)"
	return fmt.Sprintf(`assert { %s [@expl:reads] forall go_i:int. 0 <= go_i < %s.go_len -> %s -> %s };`, t.loc(at), s, condition, t.fn.reads.allows(l.elem.elem, addr))
}

func (f *frame) allows(l *layout, addr string) string {
	allowed := fmt.Sprintf("go_root_%s %s >= (go_h at GoEntry).go_next", l.name, addr)
	for _, p := range f.locations {
		if cond := p.contains(l, addr); cond != "" {
			if p.guard != "" {
				cond = conjunction("(("+p.guard+") at GoEntry)", cond)
			}
			allowed += " \\/ (" + cond + ")"
		}
	}
	return "(" + allowed + ")"
}

// A permission for a record includes its fields, but a permission for a
// pointer field never includes the object the pointer happens to point to.
func (p footprint) contains(l *layout, addr string) string {
	if p.cell == l {
		return addr + " = (" + p.addr + " at GoEntry)"
	}
	var alternatives []string
	if p.slice != nil && p.slice.elem.elem == l {
		ctor := l.project(p.slice.elem, "")
		alternatives = append(alternatives, fmt.Sprintf(`(let go_s = (%s at GoEntry) in match %s with | %s go_backing go_index -> Some go_backing = go_s.go_base /\ (%s at GoEntry) <= go_index - go_s.go_off < (%s at GoEntry) | _ -> false end)`, p.base, addr, ctor, p.lo, p.hi))
	}
	for _, proj := range l.parents {
		if cond := p.contains(proj.parent, "go_parent"); cond != "" {
			pat := proj.constructor() + " go_parent"
			if proj.field == "" {
				pat += " _"
			}
			alternatives = append(alternatives, "(match "+addr+" with | "+pat+" -> "+cond+" | _ -> false end)")
		}
	}
	return strings.Join(alternatives, " \\/ ")
}

func (t *translator) loopFrame(f *frame, label string, tg *target) []string {
	var conds []string
	if t.mem.heap[t.fn.decl.obj] {
		conds = append(conds, t.frameCondition(f, label))
	}
	for s := t.fn.scope; s != nil; s = s.parent {
		for _, v := range s.names {
			if v.mutable && v.cell == nil && !f.locals[v.name] {
				conds = append(conds, fmt.Sprintf("%s = (%s at %s)", v.name, v.name, label))
			}
		}
	}
	sort.Strings(conds)
	var lines []string
	for _, c := range conds {
		condition := "{ " + t.specLoc(f.span) + " [@expl:loop assigns] " + c + " }"
		lines = append(lines, "invariant "+condition)
		tg.exitChecks = append(tg.exitChecks, "assert "+condition+";")
	}
	return lines
}

func (t *translator) checkedLoad(at ast.Node, l *layout, addr string) string {
	name := t.tmp("read")
	return "(let " + name + " = " + addr + " in " + t.checkRead(at, l, name) + l.load(name) + ")"
}

// Infer a frame for direct writes through stable parameters. If a target
// depends on local control flow or another call, keep Why3's conservative
// write effect on the entire heap. The inferred frame is verified like an
// explicit clause, never assumed at the implementation site.
func (t *translator) inferredFrame(entry *scope) *frame {
	fs := t.fn
	var terms []specir.Expr
	unknown := false
	param := func(e ast.Expr) *specir.ExprVar {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return nil
		}
		v := entry.lookup(id.Name)
		if v == nil || fs.assigned[t.info.Uses[id]] || fs.promoted[t.info.Uses[id]] {
			return nil
		}
		if local := fs.vars[t.info.Uses[id]]; local == nil || local.name != v.name {
			return nil
		}
		return &specir.ExprVar{Name: id.Name}
	}
	write := func(lhs ast.Expr) {
		if t.valueRoot(lhs) != nil {
			return
		}
		switch x := ast.Unparen(lhs).(type) {
		case *ast.Ident:
			return
		case *ast.StarExpr:
			if p := param(x.X); p != nil {
				terms = append(terms, &specir.ExprUnary{Op: specir.UnaryDeref, Expr: p})
				return
			}
		case *ast.SelectorExpr:
			if p := param(x.X); p != nil {
				if _, ok := t.typeOf(x.X).Underlying().(*types.Pointer); ok {
					terms = append(terms, &specir.ExprSelector{Expr: p, Field: x.Sel.Name})
					return
				}
			}
		case *ast.IndexExpr:
			if p := param(x.X); p != nil {
				if _, ok := sliceElem(t.typeOf(x.X)); ok {
					terms = append(terms, p)
					return
				}
			}
		}
		unknown = true
	}
	ast.Inspect(fs.decl.decl.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.AssignStmt:
			for _, l := range n.Lhs {
				write(l)
			}
		case *ast.IncDecStmt:
			write(n.X)
		case *ast.ForStmt, *ast.RangeStmt:
			// A loop needs its own invariant for a heap frame.
			unknown = true
		case *ast.CallExpr:
			if t.mem.heap[t.calledFunc(n)] {
				unknown = true
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if b, ok := t.info.Uses[id].(*types.Builtin); ok && (b.Name() == "copy" || b.Name() == "append") {
					unknown = true
				}
			}
		}
		return !unknown
	})
	if unknown {
		return nil
	}
	return t.frame(specir.LocationSet{Specified: true, Terms: terms}, entry)
}

// A caller with a read frame must cover the callee's entire read frame.
// Freeze the actual arguments once, in Go order. The callee's footprint is
// evaluated at the call site while the caller's still uses GoEntry.
func (t *translator) callReads(call *ast.CallExpr, f *funcDecl, args []pexpr) []string {
	info := t.astData.TryGetNodeInfo(f.decl)
	if info == nil || info.FuncContract == nil || !info.FuncContract.Reads.Specified {
		t.unsupported(call, "cannot check reads across call to %s without a reads clause", f.decl.Name.Name)
	}
	set := info.FuncContract.Reads
	if set.Kind == specir.LocSetNothing {
		return nil
	}
	var lines []string
	params := f.obj.Type().(*types.Signature).Params()
	entry := &scope{names: map[string]*varInfo{}}
	for i, arg := range args {
		name := t.capture(&lines, "arg", arg.s)
		args[i] = pexpr{s: name}
		p := params.At(i)
		entry.names[p.Name()] = &varInfo{name: name, typ: p.Type()}
	}
	for _, loc := range t.frame(set, entry).locations {
		var cond string
		if loc.slice != nil {
			addr := "(" + loc.slice.elementAddress() + " " + loc.base + " go_i)"
			allowed := t.fn.reads.allows(loc.slice.elem.elem, addr)
			cond = fmt.Sprintf("forall go_i:int. %s <= go_i < %s -> %s", loc.lo, loc.hi, allowed)
		} else {
			cond = t.fn.reads.allows(loc.cell, loc.addr)
		}
		if loc.guard != "" {
			cond = loc.guard + " -> " + cond
		}
		lines = append(lines, "assert { "+t.loc(call)+" [@expl:callee reads] "+cond+" };")
	}
	return lines
}
