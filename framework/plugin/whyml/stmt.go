package whyml

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	specir "gpma/framework/gosl/ir"
)

// Statements are translated to lists of WhyML lines. A line either ends
// with ";" (a unit expression in a sequence) or with "in" (a let binding that
// scopes over the following lines). Sequences are closed by "()".

func indent(lines []string) []string {
	out := make([]string, len(lines))
	for i, l := range lines {
		out[i] = "  " + l
	}
	return out
}

// beginEnd wraps lines in a `begin ... end;` block, closing the sequence.
func beginEnd(lines []string) []string {
	out := []string{"begin"}
	out = append(out, indent(append(lines, "()"))...)
	return append(out, "end;")
}

// block translates a statement list in a new scope. Assertions located
// between the statements, from `from` to `to`, are inserted at their place.
func (t *translator) block(stmts []ast.Stmt, from, to token.Pos) []string {
	t.pushScope()
	defer t.popScope()
	var out []string
	prev := from
	for _, s := range stmts {
		out = append(out, t.assertsBetween(prev, s.Pos())...)
		out = append(out, t.stmt(s)...)
		prev = s.End()
	}
	return append(out, t.assertsBetween(prev, to)...)
}

func (t *translator) assertsBetween(from, to token.Pos) []string {
	if t.astData.Spec == nil {
		return nil
	}
	lo, hi := t.fset.Position(from).Offset, t.fset.Position(to).Offset
	var out []string
	for _, a := range t.astData.Spec.Asserts {
		if a.Span.Start >= lo && a.Span.End <= hi {
			out = append(out, "assert { "+t.clause("assertion", a.Assertion, &specCtx{scope: t.fn.scope, assertion: true})+" };")
		}
	}
	return out
}

func (t *translator) stmt(s ast.Stmt) []string {
	switch s := s.(type) {
	case *ast.EmptyStmt:
		return nil
	case *ast.DeclStmt:
		return t.declStmt(s)
	case *ast.AssignStmt:
		switch s.Tok {
		case token.DEFINE:
			return t.define(s.Lhs, s.Rhs)
		case token.ASSIGN:
			return t.assign(s)
		default:
			return t.opAssign(s)
		}
	case *ast.IncDecStmt:
		op := token.ADD
		if s.Tok == token.DEC {
			op = token.SUB
		}
		t.requireInteger(s.X)
		return t.update(s.X, func(old pexpr) pexpr {
			return t.arithOp(op, old, pexpr{s: "1"}, s)
		})
	case *ast.ExprStmt:
		return t.exprStmt(s)
	case *ast.ReturnStmt:
		return t.returnStmt(s)
	case *ast.BlockStmt:
		return beginEnd(t.block(s.List, s.Lbrace, s.Rbrace))
	case *ast.IfStmt:
		return t.ifStmt(s)
	case *ast.ForStmt:
		return t.forStmt(s, "")
	case *ast.RangeStmt:
		return t.rangeStmt(s, "")
	case *ast.SwitchStmt:
		return t.switchStmt(s, "")
	case *ast.LabeledStmt:
		switch inner := s.Stmt.(type) {
		case *ast.ForStmt:
			return t.forStmt(inner, s.Label.Name)
		case *ast.RangeStmt:
			return t.rangeStmt(inner, s.Label.Name)
		case *ast.SwitchStmt:
			return t.switchStmt(inner, s.Label.Name)
		default:
			t.unsupported(s, "labels are only supported on loops and switch statements")
		}
	case *ast.BranchStmt:
		return t.branch(s)
	default:
		t.unsupported(s, "statement %T is not supported", s)
	}
	return nil
}

// ---------------------------------------------------------------------------
// declarations and assignments

func (t *translator) declStmt(s *ast.DeclStmt) []string {
	gd := s.Decl.(*ast.GenDecl)
	switch gd.Tok {
	case token.CONST, token.TYPE:
		return nil // constants are folded by the type checker
	case token.VAR:
		var out []string
		for _, spec := range gd.Specs {
			vs := spec.(*ast.ValueSpec)
			if len(vs.Values) == 0 {
				for _, id := range vs.Names {
					obj := t.info.Defs[id]
					zero := t.zeroValue(obj.Type(), id)
					out = append(out, t.bindNew(id, obj, zero))
				}
				continue
			}
			lhs := make([]ast.Expr, len(vs.Names))
			for i, id := range vs.Names {
				lhs[i] = id
			}
			out = append(out, t.define(lhs, vs.Values)...)
		}
		return out
	}
	t.unsupported(s, "declaration %s is not supported", gd.Tok)
	return nil
}

// bindNew declares a new Go variable bound to an already translated value.
func (t *translator) bindNew(id *ast.Ident, obj types.Object, value string) string {
	if id.Name == "_" {
		return fmt.Sprintf("let _ = %s in", value)
	}
	return t.declare(id, obj).bind(value)
}

// define translates `x, y := e1, e2` (and `var x, y = e1, e2`): all right-hand
// sides are evaluated before any variable is bound.
func (t *translator) define(lhs []ast.Expr, rhs []ast.Expr) []string {
	t.checkOrder(rhs...)
	var out []string
	var values []string
	if len(rhs) == 1 && len(lhs) > 1 {
		values = t.destructure(rhs[0], len(lhs), &out)
	} else {
		for i, r := range rhs {
			values = append(values, t.value(r, t.info.TypeOf(lhs[i])).s)
		}
		if len(values) > 1 {
			for i, v := range values {
				values[i] = t.capture(&out, "r", v)
			}
		}
	}
	for i, l := range lhs {
		id := l.(*ast.Ident)
		if obj := t.info.Defs[id]; obj != nil || id.Name == "_" {
			out = append(out, t.bindNew(id, obj, values[i]))
			continue
		}
		// redeclared variable: plain assignment
		out = append(out, t.variable(t.varOf(id)).write(values[i]))
	}
	return out
}

// destructure binds the results of a multi-valued call to temporaries.
func (t *translator) destructure(call ast.Expr, n int, out *[]string) []string {
	tmps := make([]string, n)
	for i := range tmps {
		tmps[i] = t.tmp("r")
	}
	*out = append(*out, fmt.Sprintf("let (%s) = %s in", strings.Join(tmps, ", "), t.expr(call).s))
	return tmps
}

// assign translates `=`. Go assignments have two phases: the index operands
// on the left and the expressions on the right are evaluated first (in the
// usual order), then the assignments are carried out from left to right.
func (t *translator) assign(s *ast.AssignStmt) []string {
	t.checkOrder(append(append([]ast.Expr{}, s.Lhs...), s.Rhs...)...)
	if line, ok := t.swap(s); ok {
		return []string{line}
	}
	var out []string
	var places []place
	for _, lhs := range s.Lhs {
		places = append(places, t.place(lhs, &out))
	}
	var values []string
	if len(s.Rhs) == 1 && len(places) > 1 {
		values = t.destructure(s.Rhs[0], len(places), &out)
	} else {
		for i, r := range s.Rhs {
			value := t.value(r, t.info.TypeOf(s.Lhs[i])).s
			if len(places) > 1 || len(out) > 0 || !isAtomic(value) {
				value = t.capture(&out, "r", value)
			}
			values = append(values, value)
		}
	}
	for i, p := range places {
		out = append(out, p.write(values[i]))
	}
	if len(out) == 1 {
		return out
	}
	return beginEnd(out)
}

// swap recognises `a[i], a[j] = a[j], a[i]` and uses a checked swap, whose
// postcondition (exchange) lets the provers conclude permutation properties.
func (t *translator) swap(s *ast.AssignStmt) (string, bool) {
	if t.fn.reads != nil || len(s.Lhs) != 2 || len(s.Rhs) != 2 {
		return "", false
	}
	l0, ok0 := ast.Unparen(s.Lhs[0]).(*ast.IndexExpr)
	l1, ok1 := ast.Unparen(s.Lhs[1]).(*ast.IndexExpr)
	r0, ok2 := ast.Unparen(s.Rhs[0]).(*ast.IndexExpr)
	r1, ok3 := ast.Unparen(s.Rhs[1]).(*ast.IndexExpr)
	if !ok0 || !ok1 || !ok2 || !ok3 {
		return "", false
	}
	base, ok := ast.Unparen(l0.X).(*ast.Ident)
	if !ok {
		return "", false
	}
	if _, isSlice := sliceElem(t.typeOf(base)); !isSlice {
		return "", false
	}
	same := func(x, y ast.Expr) bool { return types.ExprString(x) == types.ExprString(y) }
	for _, ix := range []*ast.IndexExpr{l1, r0, r1} {
		if id, ok := ast.Unparen(ix.X).(*ast.Ident); !ok || t.info.Uses[id] != t.info.Uses[base] {
			return "", false
		}
	}
	if !same(l0.Index, r1.Index) || !same(l1.Index, r0.Index) || !t.pure(l0.Index) || !t.pure(l1.Index) {
		return "", false
	}
	l := t.layout(t.typeOf(base), base)
	l.sliceOps.swap = true
	t.mem.permutation = true
	return t.apply("go_swap_"+l.name+" go_h", t.loc(s), t.expr(base), t.expr(l0.Index), t.expr(l1.Index)).s + ";", true
}

// pure reports whether an expression has no calls (its value is the same
// wherever it is evaluated within one statement).
func (t *translator) pure(e ast.Expr) bool {
	p := true
	ast.Inspect(e, func(n ast.Node) bool {
		if _, ok := n.(*ast.CallExpr); ok && t.info.Types[n.(ast.Expr)].Value == nil {
			if tv := t.info.Types[n.(*ast.CallExpr).Fun]; !tv.IsType() {
				p = false
			}
		}
		return p
	})
	return p
}

var opAssignTok = map[token.Token]token.Token{
	token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL,
	token.QUO_ASSIGN: token.QUO, token.REM_ASSIGN: token.REM,
	token.SHL_ASSIGN: token.SHL, token.SHR_ASSIGN: token.SHR,
}

// opAssign translates `x op= y`; x is evaluated only once.
func (t *translator) opAssign(s *ast.AssignStmt) []string {
	op, ok := opAssignTok[s.Tok]
	if !ok {
		t.unsupported(s, "assignment operator %s is not supported", s.Tok)
	}
	t.checkOrder(s.Lhs[0], s.Rhs[0])
	t.requireInteger(s.Lhs[0])
	y := t.expr(s.Rhs[0])
	return t.update(s.Lhs[0], func(old pexpr) pexpr { return t.arithOp(op, old, y, s) })
}

// update captures the location once, including calls in pointer and index operands.
func (t *translator) update(lhs ast.Expr, f func(pexpr) pexpr) []string {
	var out []string
	p := t.place(lhs, &out)
	if p.addr != "" && t.fn.reads != nil {
		out = append(out, strings.TrimSpace(t.checkRead(lhs, t.layout(t.typeOf(lhs), lhs), p.addr)))
	}
	v := f(pexpr{s: p.read})
	value := v.s
	if v.call {
		value = t.capture(&out, "r", value)
	}
	out = append(out, p.write(value))
	if len(out) == 1 {
		return out
	}
	return beginEnd(out)
}

func (t *translator) exprStmt(s *ast.ExprStmt) []string {
	call, ok := ast.Unparen(s.X).(*ast.CallExpr)
	if !ok {
		t.unsupported(s, "expression statement is not supported")
	}
	if id, ok := ast.Unparen(call.Fun).(*ast.Ident); ok {
		if b, ok := t.info.Uses[id].(*types.Builtin); ok && b.Name() == "panic" {
			// A panic must be unreachable.
			return []string{"(" + t.loc(s) + " [@expl:unreachable panic] absurd);"}
		}
	}
	t.checkOrder(call)
	e := t.expr(call)
	if tup, ok := t.typeOf(call).(*types.Tuple); ok && tup.Len() == 0 {
		return []string{e.s + ";"}
	}
	return []string{fmt.Sprintf("let _ = %s in", e.s)}
}

func (t *translator) returnStmt(s *ast.ReturnStmt) []string {
	fs := t.fn
	checks := t.leavingLoops(nil, false)
	switch {
	case len(fs.resTypes) == 0:
		return append(checks, "(return ());")
	case len(s.Results) == 0:
		// bare return with named results
		var names []string
		for _, v := range fs.results {
			names = append(names, t.variable(v).read)
		}
		return append(checks, "(return "+tupleOf(names)+");")
	}
	t.checkOrder(s.Results...)
	// Explicit return expressions are assigned to the named results before
	// returning. A caller can observe that assignment through a returned alias.
	promoted := false
	for _, v := range fs.results {
		promoted = promoted || v.cell != nil
	}
	if len(s.Results) == 1 && !promoted && len(checks) == 0 {
		return []string{"(return " + t.value(s.Results[0], fs.resTypes[0]).s + ");"}
	}
	var out, vals []string
	if len(s.Results) == 1 && len(fs.resTypes) > 1 {
		vals = t.destructure(s.Results[0], len(fs.resTypes), &out)
	} else {
		for i, r := range s.Results {
			vals = append(vals, t.capture(&out, "r", t.value(r, fs.resTypes[i]).s))
		}
	}
	for i, v := range fs.results {
		if v.cell != nil {
			out = append(out, t.variable(v).write(vals[i]))
		}
	}
	out = append(out, checks...)
	out = append(out, "(return "+tupleOf(vals)+");")
	if len(out) > 1 {
		return beginEnd(out)
	}
	return out
}

func tupleOf(xs []string) string {
	if len(xs) == 1 {
		return xs[0]
	}
	return "(" + strings.Join(xs, ", ") + ")"
}

// ---------------------------------------------------------------------------
// control flow

func (t *translator) ifStmt(s *ast.IfStmt) []string {
	t.pushScope()
	defer t.popScope()
	var out []string
	if s.Init != nil {
		out = append(out, t.stmt(s.Init)...)
	}
	cond := t.expr(s.Cond)
	out = append(out, "if "+cond.s+" then begin")
	out = append(out, indent(append(t.block(s.Body.List, s.Body.Lbrace, s.Body.Rbrace), "()"))...)
	if s.Else != nil {
		out = append(out, "end else begin")
		var els []string
		if b, ok := s.Else.(*ast.BlockStmt); ok {
			els = t.block(b.List, b.Lbrace, b.Rbrace)
		} else {
			els = t.stmt(s.Else)
		}
		out = append(out, indent(append(els, "()"))...)
	}
	out = append(out, "end;")
	if s.Init != nil {
		return beginEnd(out)
	}
	return out
}

func (t *translator) pushTarget(tg *target) { t.fn.targets = append(t.fn.targets, tg) }
func (t *translator) popTarget()            { t.fn.targets = t.fn.targets[:len(t.fn.targets)-1] }

func (t *translator) innermostLoop() *target {
	for i := len(t.fn.targets) - 1; i >= 0; i-- {
		if t.fn.targets[i].isLoop {
			return t.fn.targets[i]
		}
	}
	return nil
}

// Why3 checks loop invariants on back edges. Other exits need explicit
// checks, including loops crossed by a labeled break or continue.
func (t *translator) leavingLoops(to *target, continuing bool) []string {
	var checks []string
	for i := len(t.fn.targets) - 1; i >= 0; i-- {
		tg := t.fn.targets[i]
		if tg == to && continuing {
			break
		}
		checks = append(checks, tg.exitChecks...)
		if tg == to {
			break
		}
	}
	return checks
}

func (t *translator) branch(s *ast.BranchStmt) []string {
	find := func(loopOnly bool) *target {
		for i := len(t.fn.targets) - 1; i >= 0; i-- {
			tg := t.fn.targets[i]
			if s.Label != nil {
				if tg.label == s.Label.Name {
					return tg
				}
				continue
			}
			if tg.isLoop || !loopOnly {
				return tg
			}
		}
		t.unsupported(s, "%s outside of a loop", s.Tok)
		return nil
	}
	switch s.Tok {
	case token.BREAK:
		tg := find(false)
		checks := t.leavingLoops(tg, false)
		if tg.isLoop && tg == t.innermostLoop() {
			return append(checks, "break;")
		}
		// break in a switch leaves the switch; break L leaves an outer loop
		if tg.breakExc == "" {
			tg.breakExc = t.newException("Break")
		}
		return append(checks, "(raise "+tg.breakExc+");")
	case token.CONTINUE:
		tg := find(true)
		if tg == t.innermostLoop() && !tg.hasPost {
			return []string{"continue;"}
		}
		// Go runs the post statement of the loop on continue; WhyML's
		// continue would skip it.
		if tg.contExc == "" {
			tg.contExc = t.newException("Continue")
		}
		return append(t.leavingLoops(tg, true), "(raise "+tg.contExc+");")
	}
	t.unsupported(s, "%s is not supported", s.Tok)
	return nil
}

// loopAnnotations renders the invariants and the variant of a loop.
func (t *translator) loopAnnotations(loop ast.Stmt, extra []string, autoVariant string, pre *[]string, tg *target) []string {
	out := extra
	if t.mem.heap[t.fn.decl.obj] {
		out = append(out, "invariant { [@expl:monotone allocation] (old go_h).go_next <= go_h.go_next }")
	}
	var spec *specir.LoopSpec
	if info := t.astData.TryGetNodeInfo(loop); info != nil {
		spec = info.LoopSpec
	}
	if spec != nil {
		c := &specCtx{scope: t.fn.scope, loop: true}
		for _, inv := range spec.Invariants {
			out = append(out, "invariant { "+t.clause("loop invariant", inv, c)+" }")
		}
		if f := t.frame(spec.Assigns, t.fn.scope); f != nil {
			label := t.fresh("LoopEntry")
			*pre = append(*pre, "label "+label+" in")
			out = append(out, t.loopFrame(f, label, tg)...)
		}
		if spec.Variant != nil {
			v := t.term(spec.Variant, c)
			out = append(out, fmt.Sprintf("variant { %s [@expl:loop variant] %s }", t.specLoc(spec.Variant.GetSpan()), t.asInt(v, spec.Variant)))
			autoVariant = ""
		}

	}
	if autoVariant != "" {
		out = append(out, "variant { "+autoVariant+" }")
	}
	return out
}

// loop assembles
//
//	[try] while cond do annotations [try] body [with Continue -> ()]; post done [with Break -> ()]
func loopLines(cond string, annots, body, post []string, tg *target) []string {
	inner := body
	if tg.contExc != "" {
		inner = []string{"try"}
		inner = append(inner, indent(append(body, "()"))...)
		inner = append(inner, "with "+tg.contExc+" -> () end;")
	}
	inner = append(inner, post...)
	loop := []string{"while " + cond + " do"}
	loop = append(loop, indent(annots)...)
	loop = append(loop, indent(append(inner, "()"))...)
	loop = append(loop, "done;")
	if tg.breakExc != "" {
		wrapped := []string{"try"}
		wrapped = append(wrapped, indent(append(loop, "()"))...)
		return append(wrapped, "with "+tg.breakExc+" -> () end;")
	}
	return loop
}

func (t *translator) forStmt(s *ast.ForStmt, label string) []string {
	t.pushScope()
	defer t.popScope()
	var out []string
	var iteration []types.Object
	if init, ok := s.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
		for _, x := range init.Lhs {
			id := x.(*ast.Ident)
			if obj := t.info.Defs[id]; id.Name != "_" && (t.fn.promoted[obj] || t.mem.specCells[obj]) {
				t.fn.iteration[obj] = true
				iteration = append(iteration, obj)
			}
		}
	}
	if s.Init != nil {
		out = append(out, t.stmt(s.Init)...)
	}
	cond := "true"
	if s.Cond != nil {
		cond = t.expr(s.Cond).s
	}
	tg := &target{isLoop: true, label: label, hasPost: s.Post != nil || len(iteration) > 0}
	annots := t.loopAnnotations(s, nil, "", &out, tg)
	t.pushTarget(tg)
	body := t.block(s.Body.List, s.Body.Lbrace, s.Body.Rbrace)
	t.popTarget()
	// Go 1.22 creates the next iteration's variables before running post.
	var post []string
	for _, obj := range iteration {
		v := t.fn.vars[obj]
		post = append(post, v.name+" <- "+v.cell.allocate(v.cell.load(v.name))+";")
	}
	if s.Post != nil {
		post = append(post, t.stmt(s.Post)...)
	}
	out = append(out, loopLines(cond, annots, body, post, tg)...)
	if s.Cond != nil && !t.pure(s.Cond) {
		// The final false condition may itself have mutated the heap.
		out = append(out, tg.exitChecks...)
	}
	if s.Init != nil || tg.breakExc != "" {
		return beginEnd(out)
	}
	return out
}

// rangeStmt translates integer, array, pointer-to-array and slice ranges.
// It freezes the iteration count and the array value or slice header.
func (t *translator) rangeStmt(s *ast.RangeStmt, label string) []string {
	t.pushScope()
	defer t.popScope()
	var out []string

	xt := t.typeOf(s.X)
	n := t.tmp("n")
	switch a := xt.Underlying().(type) {
	case *types.Slice:
		x := t.capture(&out, "rng", t.expr(s.X).s)
		out = append(out, fmt.Sprintf("let %s = %s.go_len in", n, x))
		read := func(i string) string {
			l := t.layout(xt, s.X)
			if t.fn.reads != nil {
				return t.checkedLoad(s.X, l.elem.elem, fmt.Sprintf("(%s %s %s %s)", t.loc(s.X), l.elementAddress(), x, i))
			}
			return fmt.Sprintf("(%s %s go_h %s %s)", t.loc(s.X), l.get(), x, i)
		}
		return t.rangeLoop(s, label, out, n, read)
	case *types.Array:
		// With at most one iteration variable a constant length suppresses
		// evaluation, even for an expression like *nilArrayPointer.
		if blank(s.Value) && t.pure(s.X) {
			out = append(out, fmt.Sprintf("let %s = %d in", n, a.Len()))
			return t.rangeLoop(s, label, out, n, nil)
		}
		// A single immutable snapshot is the Go range copy.
		x := t.capture(&out, "rng", t.expr(s.X).s)
		out = append(out, fmt.Sprintf("let %s = %d in", n, a.Len()))
		return t.rangeLoop(s, label, out, n, func(i string) string { return "(M.get " + x + " " + i + ")" })
	case *types.Pointer:
		if arr, ok := a.Elem().Underlying().(*types.Array); ok {
			if blank(s.Value) && t.pure(s.X) {
				out = append(out, fmt.Sprintf("let %s = %d in", n, arr.Len()))
				return t.rangeLoop(s, label, out, n, nil)
			}
			x := t.capture(&out, "rng", t.expr(s.X).s)
			out = append(out, fmt.Sprintf("let %s = %d in", n, arr.Len()))
			return t.rangeLoop(s, label, out, n, func(i string) string { return "(M.get " + t.deref(pexpr{s: x}, a.Elem(), s.X).s + " " + i + ")" })
		}
	}
	if isInteger(xt) {
		out = append(out, fmt.Sprintf("let %s = (let go_n = %s in if go_n > 0 then go_n else 0) in", n, t.expr(s.X).s))
		return t.rangeLoop(s, label, out, n, nil)
	}
	t.unsupported(s, "range over %s is not supported", xt)
	return nil
}

func blank(e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	return e == nil || ok && id.Name == "_"
}

// rangeLoop emits the counting loop of a range statement. n is the (already
// bound) number of iterations, and elemRead, for slices, reads the element at
// an index.
func (t *translator) rangeLoop(s *ast.RangeStmt, label string, out []string, n string, elemRead func(string) string) []string {
	var counter string
	var key *ast.Ident
	if id, ok := s.Key.(*ast.Ident); s.Tok == token.DEFINE && ok && id.Name != "_" {
		obj := t.info.Defs[id]
		if t.fn.assigned[obj] || t.fn.promoted[obj] || t.mem.specCells[obj] {
			key = id
			counter = t.tmp("i")
			t.fn.scope.names[id.Name] = &varInfo{name: counter, typ: obj.Type()}
		} else {
			counter = t.declare(id, obj).name
		}
	} else {
		counter = t.tmp("i")
	}
	out = append(out, fmt.Sprintf("let ref %s = 0 in", counter))
	tg := &target{isLoop: true, label: label, hasPost: true}
	annots := t.loopAnnotations(s, []string{
		fmt.Sprintf("invariant { [@expl:range index] 0 <= %s <= %s }", counter, n),
	}, fmt.Sprintf("%s - %s", n, counter), &out, tg)

	t.pushTarget(tg)
	t.pushScope()
	var body []string
	if s.Tok == token.ASSIGN {
		var dst []place
		var vals []string
		if !blank(s.Key) {
			dst = append(dst, t.place(s.Key, &body))
			vals = append(vals, counter)
		}
		if !blank(s.Value) {
			dst = append(dst, t.place(s.Value, &body))
			vals = append(vals, t.capture(&body, "elem", elemRead(counter)))
		}
		for i, p := range dst {
			body = append(body, p.write(vals[i]))
		}
	} else {
		if key != nil {
			body = append(body, t.bindNew(key, t.info.Defs[key], counter))
		}
		if !blank(s.Value) {
			id := s.Value.(*ast.Ident)
			body = append(body, t.bindNew(id, t.info.Defs[id], elemRead(counter)))
		}
	}
	body = append(body, t.block(s.Body.List, s.Body.Lbrace, s.Body.Rbrace)...)
	t.popScope()
	t.popTarget()

	post := []string{fmt.Sprintf("%s <- %s + 1;", counter, counter)}
	cond := fmt.Sprintf("(%s < %s)", counter, n)
	out = append(out, loopLines(cond, annots, body, post, tg)...)
	return beginEnd(out)
}

// switchStmt translates an expression switch to an if/else chain. The tag is
// evaluated once; cases are tried top to bottom and left to right; default
// runs if no case matches, wherever it appears.
func (t *translator) switchStmt(s *ast.SwitchStmt, label string) []string {
	t.pushScope()
	defer t.popScope()
	var out []string
	if s.Init != nil {
		out = append(out, t.stmt(s.Init)...)
	}
	tag := ""
	var tagType types.Type
	if s.Tag != nil {
		tagType = t.typeOf(s.Tag)
		tag = t.tmp("tag")
		out = append(out, fmt.Sprintf("let %s = %s in", tag, t.expr(s.Tag).s))
	}
	tg := &target{label: label}
	t.pushTarget(tg)
	var defaultBody []string
	type arm struct {
		cond string
		body []string
	}
	var arms []arm
	for _, st := range s.Body.List {
		cc := st.(*ast.CaseClause)
		for _, b := range cc.Body {
			if br, ok := b.(*ast.BranchStmt); ok && br.Tok == token.FALLTHROUGH {
				t.unsupported(br, "fallthrough is not supported")
			}
		}
		end := cc.End()
		body := t.block(cc.Body, cc.Colon, end)
		if cc.List == nil {
			defaultBody = body
			continue
		}
		var conds []string
		for _, e := range cc.List {
			if s.Tag == nil {
				conds = append(conds, t.expr(e).s)
				continue
			}
			if isBool(tagType) {
				v := t.expr(e).s
				conds = append(conds, fmt.Sprintf("(if %s then %s else not %s)", tag, v, v))
				continue
			}
			if !t.info.Types[e].IsNil() && ambiguousEquality(tagType) {
				t.unsupported(e, "comparison of pointers to zero-size variables is implementation-dependent")
			}
			l, r := pexpr{s: tag}, t.value(e, tagType)
			switch tagType.Underlying().(type) {
			case *types.Pointer:
				conds = append(conds, t.apply("go_equal", "", l, r).s)
			case *types.Slice:
				conds = append(conds, "(go_equal "+tag+".go_base None)")
			case *types.Struct, *types.Array:
				conds = append(conds, t.apply(t.equality(tagType, s.Tag), "", l, r).s)
			default:
				if !isInteger(tagType) {
					t.unsupported(s.Tag, "switch on %s is not supported", tagType)
				}
				conds = append(conds, t.infix("=", "", l, r).s)
			}
		}
		arms = append(arms, arm{cond: strings.Join(conds, " || "), body: body})
	}
	t.popTarget()

	var chain []string
	for i, a := range arms {
		kw := "if"
		if i > 0 {
			kw = "end else if"
		}
		chain = append(chain, kw+" "+a.cond+" then begin")
		chain = append(chain, indent(append(a.body, "()"))...)
	}
	if len(arms) > 0 {
		chain = append(chain, "end else begin")
		chain = append(chain, indent(append(defaultBody, "()"))...)
		chain = append(chain, "end;")
	} else {
		chain = beginEnd(defaultBody)
	}
	if tg.breakExc != "" {
		wrapped := []string{"try"}
		wrapped = append(wrapped, indent(append(chain, "()"))...)
		chain = append(wrapped, "with "+tg.breakExc+" -> () end;")
	}
	out = append(out, chain...)
	return beginEnd(out)
}
