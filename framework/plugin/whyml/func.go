package whyml

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"

	specir "gpma/framework/gosl/ir"
)

// varInfo is a Go variable visible to the translation.
type varInfo struct {
	perIteration bool   // a Go 1.22 for-init variable with observable identity
	name         string // WhyML name
	typ          types.Type
	cell         *layout // promoted local, name denotes its address
	mutable      bool    // bound with `let ref`
	// entry, for a parameter assigned in the body, is the WhyML parameter
	// holding the value passed by the caller; name is then a local `ref`.
	entry string
}

// scope maps Go names to variables; annotations refer to variables by name.
type scope struct {
	parent *scope
	names  map[string]*varInfo
}

func (s *scope) lookup(name string) *varInfo {
	for ; s != nil; s = s.parent {
		if v, ok := s.names[name]; ok {
			return v
		}
	}
	return nil
}

// target is a statement that `break` or `continue` may refer to.
type target struct {
	exitChecks []string // loop frame on control transfers that skip the back edge
	isLoop     bool
	label      string
	hasPost    bool // a for loop with a post statement
	breakExc   string
	contExc    string
}

type funcState struct {
	entryLabel         bool
	iteration          map[types.Object]bool
	reads              *frame
	decl               *funcDecl
	vars               map[types.Object]*varInfo
	used               map[string]bool
	scope              *scope
	targets            []*target
	results            []*varInfo // named results, nil if unnamed
	resTypes           []types.Type
	assigned, promoted map[types.Object]bool
	tmp                int
}

func (t *translator) fresh(base string) string {
	fs := t.fn
	name := base
	for i := 1; fs.used[name] || t.globalUsed[name]; i++ {
		name = fmt.Sprintf("%s%d", base, i)
	}
	fs.used[name] = true
	return name
}

func (t *translator) tmp(prefix string) string {
	t.fn.tmp++
	return t.fresh(fmt.Sprintf("%s%d", prefix, t.fn.tmp))
}

func (t *translator) pushScope() {
	t.fn.scope = &scope{parent: t.fn.scope, names: map[string]*varInfo{}}
}
func (t *translator) popScope() { t.fn.scope = t.fn.scope.parent }

// declare introduces a Go variable in the current scope.
func (t *translator) declare(id *ast.Ident, obj types.Object) *varInfo {
	v := &varInfo{
		name:    t.fresh(lident(id.Name)),
		typ:     obj.Type(),
		mutable: t.fn.assigned[obj],
	}
	if t.fn.promoted[obj] || t.mem.specCells[obj] {
		v.perIteration = t.fn.iteration[obj]
		v.cell = t.layout(obj.Type(), id)
	}
	t.fn.vars[obj] = v
	if id.Name != "_" {
		t.fn.scope.names[id.Name] = v
	}
	return v
}

func (t *translator) varOf(id *ast.Ident) *varInfo {
	obj := t.info.Uses[id]
	if obj == nil {
		obj = t.info.Defs[id]
	}
	if v := t.fn.vars[obj]; v != nil {
		return v
	}
	if _, isVar := obj.(*types.Var); isVar {
		t.unsupported(id, "package-level variable %s is not supported", id.Name)
	}
	t.unsupported(id, "identifier %s is not supported here", id.Name)
	return nil
}

// kwPlaceholder starts a translated function; funcGroup replaces it with
// `let`, `let rec` or `with` once it knows which functions were translated.
const kwPlaceholder = "\x00KW\x00"

func (t *translator) function(f *funcDecl, diverges bool) (out string) {
	defer func() {
		if r := recover(); r != nil {
			u, ok := r.(unsupportedError)
			if !ok {
				panic(r)
			}
			pos := t.fset.Position(u.pos)
			if !u.pos.IsValid() {
				pos = t.fset.Position(f.decl.Pos())
			}
			t.diags = append(t.diags, Diagnostic{Pos: pos, Message: fmt.Sprintf("%s (function %s not translated)", u.msg, f.decl.Name.Name)})
			out = fmt.Sprintf("(* %s: not translated: %s *)\n", f.decl.Name.Name, strings.ReplaceAll(u.msg, "*)", "* )"))
		}
	}()

	sig := f.obj.Type().(*types.Signature)
	fs := &funcState{
		decl:      f,
		iteration: map[types.Object]bool{},
		vars:      map[types.Object]*varInfo{},
		used:      map[string]bool{},
	}
	fs.assigned, fs.promoted = t.storage(f.decl.Body)
	t.fn = fs
	defer func() { t.fn = nil }()
	t.pushScope()

	var header strings.Builder
	fmt.Fprintf(&header, "%s %s", kwPlaceholder, f.name)

	if t.mem.heap[f.obj] {
		header.WriteString(" (ref go_h: go_heap)")
	}
	var prologue, contract []string
	var params []*ast.Ident
	for _, field := range f.decl.Type.Params.List {
		if len(field.Names) == 0 {
			params = append(params, ast.NewIdent("_"))
			continue
		}
		params = append(params, field.Names...)
	}
	// In contracts, parameters denote the values passed by the caller.
	entryScope := &scope{names: map[string]*varInfo{}}
	for i, id := range params {
		pv := sig.Params().At(i)
		v := t.declare(id, pv)
		fmt.Fprintf(&header, " (%s: %s)", v.name, t.whyType(pv.Type(), id))
		if live := t.layout(pv.Type(), id).live(v.name); live != "" {
			contract = append(contract, "requires { [@expl:allocated input] "+live+" }")
		}
		entryScope.names[id.Name] = &varInfo{name: v.name, typ: v.typ}
		if v.mutable || v.cell != nil {
			// Go parameters are mutable local variables.
			v.entry = v.name
			v.name = t.fresh(v.name)
			prologue = append(prologue, v.bind(v.entry))
		}
	}
	if len(params) == 0 {
		header.WriteString(" ()")
	}

	res := sig.Results()
	var resTypes []string
	for i := 0; i < res.Len(); i++ {
		fs.resTypes = append(fs.resTypes, res.At(i).Type())
		resTypes = append(resTypes, t.whyType(res.At(i).Type(), f.decl.Type.Results))
	}
	switch len(resTypes) {
	case 0:
		header.WriteString(" : unit")
	case 1:
		header.WriteString(" : " + resTypes[0])
	default:
		header.WriteString(" : (" + strings.Join(resTypes, ", ") + ")")
	}

	// Named results are variables initialised to their zero value.
	contractScope := entryScope
	var resultNames []string // spec names of \result_N
	if res.Len() > 0 && res.At(0).Name() != "" {
		resultScope := &scope{parent: contractScope, names: map[string]*varInfo{}}
		i := 0
		for _, field := range f.decl.Type.Results.List {
			for _, id := range field.Names {
				obj := t.info.Defs[id]
				v := t.declare(id, obj)
				fs.results = append(fs.results, v)
				prologue = append(prologue, v.bind(t.zeroValue(obj.Type(), id)))
				if id.Name != "_" {
					// In postconditions, a named result denotes the returned value.
					resultScope.names[id.Name] = &varInfo{name: resultName(res.Len(), i), typ: obj.Type()}
				}
				i++
			}
		}
		contractScope = resultScope
	}
	for i := 0; i < res.Len(); i++ {
		resultNames = append(resultNames, resultName(res.Len(), i))
	}

	var writes *frame
	if info := t.astData.TryGetNodeInfo(f.decl); info != nil && info.FuncContract != nil {
		fc := info.FuncContract
		pre := &specCtx{scope: entryScope}
		for _, r := range fc.Requires {
			contract = append(contract, "requires { "+t.clause("requires", r, pre)+" }")
		}
		post := &specCtx{scope: contractScope, results: resultNames, resTypes: fs.resTypes, post: true}
		for _, e := range fc.Ensures {
			p := t.clause("ensures", e, post)
			if len(resultNames) > 1 {
				contract = append(contract, fmt.Sprintf("returns { (%s) -> %s }", strings.Join(resultNames, ", "), p))
			} else {
				contract = append(contract, "ensures { "+p+" }")
			}
		}
		if len(fc.Behaviors) > 0 {
			t.unsupported(f.decl, "named behaviors are not supported")
		}
		fs.reads = t.frame(fc.Reads, entryScope)
		fs.entryLabel = fs.reads != nil && t.mem.heap[f.obj]
		writes = t.frame(fc.Assigns, entryScope)
	}
	if t.mem.heap[f.obj] {
		source, kind := t.loc(f.decl.Name), "inferred frame"
		if writes == nil {
			writes = t.inferredFrame(entryScope)
		} else {
			source, kind = t.specLoc(writes.span), "assigns"
		}
		if writes != nil {
			contract = append(contract, "ensures { "+source+" [@expl:"+kind+"] "+t.frameCondition(writes, "")+" }")
		} else {
			contract = append(contract, "ensures { [@expl:monotone allocation] (old go_h).go_next <= go_h.go_next }")
		}
	}
	if diverges {
		contract = append(contract, "diverges")
	}

	body := t.block(f.decl.Body.List, f.decl.Body.Lbrace, f.decl.Body.Rbrace)
	t.popScope()

	var sb strings.Builder
	sb.WriteString(header.String() + "\n")
	for _, c := range contract {
		sb.WriteString("  " + c + "\n")
	}
	sb.WriteString("=\n")
	if fs.entryLabel {
		sb.WriteString("  label GoEntry in\n")
	}
	for _, l := range prologue {
		sb.WriteString("  " + l + "\n")
	}
	for _, l := range body {
		sb.WriteString("  " + l + "\n")
	}
	if res.Len() > 0 {
		// Go requires a terminating statement, so this point is unreachable.
		sb.WriteString("  absurd\n")
	} else {
		sb.WriteString("  ()\n")
	}
	return sb.String()
}

func resultName(n, i int) string {
	if n == 1 {
		return "result"
	}
	return fmt.Sprintf("result%d", i)
}

// clause translates one requires/ensures/invariant/assert predicate, adding
// its Go source location and label for Why3's reports.
func (t *translator) clause(kind string, np specir.NamedPredicate, c *specCtx) string {
	expl := kind
	if np.Label != "" {
		expl += " " + np.Label
	}
	p := t.pred(np.Expr, c)
	return strings.TrimSpace(fmt.Sprintf("%s [@expl:%s] %s", t.specLoc(np.Span), expl, p))
}
