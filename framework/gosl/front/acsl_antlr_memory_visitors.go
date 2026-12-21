package front

import (
	acsl "gpma/framework/gosl/front/generated/grammar/acsl"
	specir "gpma/framework/gosl/ir"

	"github.com/antlr4-go/antlr/v4"
)

func (b *ACSLBuilder) VisitNull_term(ctx *acsl.Null_termContext) interface{} {
	return &specir.ExprLiteral{
		BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)},
		Kind:     specir.LitNull,
	}
}

func (b *ACSLBuilder) VisitLength_term(ctx *acsl.Length_termContext) interface{} {
	return b.memoryCall(ctx, ctx.One_label(), b.termToExpr(ctx.Term()))
}

func (b *ACSLBuilder) VisitValid_pred(ctx *acsl.Valid_predContext) interface{} {
	return b.memoryCall(ctx, ctx.One_label(), b.tsetToExpr(ctx.Location_address().Tset()))
}

func (b *ACSLBuilder) VisitValid_read_pred(ctx *acsl.Valid_read_predContext) interface{} {
	return b.memoryCall(ctx, ctx.One_label(), b.tsetToExpr(ctx.Location_address().Tset()))
}

func (b *ACSLBuilder) VisitInitialized_pred(ctx *acsl.Initialized_predContext) interface{} {
	return b.memoryCall(ctx, ctx.One_label(), b.tsetToExpr(ctx.Location_address().Tset()))
}

func (b *ACSLBuilder) VisitSeparated_pred(ctx *acsl.Separated_predContext) interface{} {
	args := []specir.Expr{b.tsetToExpr(ctx.Location_address().Tset())}
	for _, addr := range ctx.Location_addresses().AllLocation_address() {
		args = append(args, b.tsetToExpr(addr.Tset()))
	}
	return b.memoryCall(ctx, nil, args...)
}

func (b *ACSLBuilder) memoryCall(ctx antlr.ParserRuleContext, label acsl.IOne_labelContext, args ...specir.Expr) specir.Expr {
	base := specir.BaseExpr{Span: b.blockSpan(ctx)}
	call := &specir.ExprCall{BaseExpr: base, Name: ctx.GetStart().GetText(), Args: args}
	if label == nil || label.Label_id().GetText() == "Here" {
		return call
	}
	switch label.Label_id().GetText() {
	case "Pre", "Old":
		return &specir.ExprOld{BaseExpr: base, Inner: call}
	default:
		return &specir.ExprVar{BaseExpr: base, Name: ctx.GetText()}
	}
}

func (b *ACSLBuilder) VisitPointer_structure_field_access_term(ctx *acsl.Pointer_structure_field_access_termContext) interface{} {
	return &specir.ExprSelector{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Expr: b.termToExpr(ctx.Term()), Field: ctx.Id().GetText()}
}

func (b *ACSLBuilder) VisitTset_deref(ctx *acsl.Tset_derefContext) interface{} {
	return &specir.ExprUnary{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Op: specir.UnaryDeref, Expr: b.tsetToExpr(ctx.Tset())}
}

func (b *ACSLBuilder) VisitTset_addr(ctx *acsl.Tset_addrContext) interface{} {
	return &specir.ExprUnary{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Op: specir.UnaryAddr, Expr: b.tsetToExpr(ctx.Tset())}
}

func (b *ACSLBuilder) VisitTset_member_access(ctx *acsl.Tset_member_accessContext) interface{} {
	return &specir.ExprSelector{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Expr: b.tsetToExpr(ctx.Tset()), Field: ctx.Id().GetText()}
}

func (b *ACSLBuilder) VisitTset_pointer_access(ctx *acsl.Tset_pointer_accessContext) interface{} {
	return &specir.ExprSelector{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Expr: b.tsetToExpr(ctx.Tset()), Field: ctx.Id().GetText()}
}

func (b *ACSLBuilder) VisitTset_array_access(ctx *acsl.Tset_array_accessContext) interface{} {
	return &specir.ExprIndex{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Base: b.tsetToExpr(ctx.Tset(0)), Index: b.tsetToExpr(ctx.Tset(1))}
}

func (b *ACSLBuilder) VisitTset_range(ctx *acsl.Tset_rangeContext) interface{} {
	r := &specir.ExprCall{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Name: `\range`, Args: make([]specir.Expr, 2)}
	for _, term := range ctx.AllTerm() {
		i := 0
		if term.GetStart() != ctx.GetStart() {
			i = 1
		}
		r.Args[i] = b.termToExpr(term)
	}
	return r
}

func (b *ACSLBuilder) VisitFresh_pred(ctx *acsl.Fresh_predContext) interface{} {
	if ctx.Two_labels() != nil {
		return &specir.ExprVar{BaseExpr: specir.BaseExpr{Span: b.blockSpan(ctx)}, Name: ctx.GetText()}
	}
	return b.memoryCall(ctx, nil, b.termToExpr(ctx.Term(0)), b.termToExpr(ctx.Term(1)))
}

func (b *ACSLBuilder) VisitTset_paren(ctx *acsl.Tset_parenContext) interface{} {
	return b.tsetToExpr(ctx.Tset())
}
