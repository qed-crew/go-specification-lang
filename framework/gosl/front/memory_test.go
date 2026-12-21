package front

import (
	"encoding/json"
	"strings"
	"testing"

	specir "gpma/framework/gosl/ir"
)

func memoryContract(text string) (*specir.SpecModule, error) {
	return BuildSpecModule([]RawSpecBlock{{
		Text: text, Start: specir.Position{File: "input.go", Line: 1, Column: 1},
		End: specir.Position{File: "input.go", Offset: len(text)},
	}})
}

func TestMemoryContractRoundTrip(t *testing.T) {
	t.Chdir(t.TempDir())
	const src = `/*@ requires \valid(p); reads *p; writes q.X, a[0..n-1]; ensures *p == \old(*p); */`
	mod, err := memoryContract(src)
	if err != nil {
		t.Fatal(err)
	}
	if len(mod.FuncContracts) != 1 {
		t.Fatalf("contracts: %v", mod.FuncContracts)
	}
	data, err := json.Marshal(mod.FuncContracts[0])
	if err != nil {
		t.Fatal(err)
	}
	var fc specir.FuncContract
	if err := json.Unmarshal(data, &fc); err != nil {
		t.Fatal(err)
	}
	if !fc.Reads.Specified || !fc.Assigns.Specified || len(fc.Reads.Terms) != 1 || len(fc.Assigns.Terms) != 2 {
		t.Fatalf("missing locations: %s", data)
	}
	if u, ok := fc.Reads.Terms[0].(*specir.ExprUnary); !ok || u.Op != specir.UnaryDeref {
		t.Fatalf("expected *p, got %#v", fc.Reads.Terms[0])
	}
	if f, ok := fc.Assigns.Terms[0].(*specir.ExprSelector); !ok || f.Field != "X" {
		t.Fatalf("expected q.X, got %#v", fc.Assigns.Terms[0])
	}
	idx, ok := fc.Assigns.Terms[1].(*specir.ExprIndex)
	if !ok {
		t.Fatalf("expected a range, got %#v", fc.Assigns.Terms[1])
	}
	if r, ok := idx.Index.(*specir.ExprCall); !ok || r.Name != `\range` || len(r.Args) != 2 || specir.Format(r.Args[0]) != "0" || !strings.Contains(specir.Format(r.Args[1]), "n") {
		t.Fatalf("bad range: %#v", idx.Index)
	}
	span := fc.Assigns.Span
	if span.Start < 0 || span.End > len(src) || src[span.Start:span.End] != "writes q.X, a[0..n-1];" {
		t.Fatalf("lost source location: %#v", span)
	}
	if len(fc.Ensures) != 1 || !strings.Contains(specir.Format(fc.Ensures[0].Expr), "*p") {
		t.Fatalf("bad postcondition: %s", data)
	}
}

func TestMemoryFramePresence(t *testing.T) {
	t.Chdir(t.TempDir())
	mod, err := memoryContract(`/*@ assigns \nothing; */`)
	if err != nil {
		t.Fatal(err)
	}
	fc := mod.FuncContracts[0]
	if !fc.Assigns.Specified || fc.Assigns.Kind != specir.LocSetNothing || fc.Reads.Specified {
		t.Fatalf("wrong frame presence: %+v", fc)
	}
	for _, src := range []string{
		`/*@ assigns \nothing; writes *p; */`,
		`/*@ reads *p; reads *q; */`,
		`/*@ loop assigns i; loop assigns j; */`,
	} {
		if _, err := memoryContract(src); err == nil || !strings.Contains(err.Error(), "duplicate") {
			t.Errorf("expected a duplicate clause error for %s, got %v", src, err)
		}
	}
}
