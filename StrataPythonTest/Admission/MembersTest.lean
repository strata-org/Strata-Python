/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Members
meta import StrataPython.Admission.Members

/-! # Tests of the member rules' helpers

How a call's arguments count for its signature (`callShape`), the form of each read that
`getattr` or `hasattr` makes (`readForms`), and the fields of a literal format string of
`str.format` that the name rules reject (`formatFieldProblem?`). `admission_tests` runs the rules
on whole programs.
-/

namespace StrataPython.Admission.MembersTest

open StrataPython.Admission
open StrataPython (expr keyword)
open StrataDDM (SourceRange)

/-- The range from byte `a` to byte `b`. -/
private def rng (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

private def nm (x : String) : expr SourceRange :=
  .Name (rng 0 x.length) ⟨rng 0 x.length, x⟩ (.Load (rng 0 0))

private def str (s : String) : expr SourceRange :=
  .Constant (rng 0 0) (.ConString (rng 0 0) ⟨rng 0 0, s⟩) ⟨rng 0 0, none⟩

private def star (e : expr SourceRange) : expr SourceRange := .Starred (rng 0 0) e (.Load (rng 0 0))

private def list (es : Array (expr SourceRange)) : expr SourceRange :=
  .List (rng 0 0) ⟨rng 0 0, es⟩ (.Load (rng 0 0))

private def kw (k : Option String) (v : expr SourceRange) : keyword SourceRange :=
  .mk_keyword (rng 0 0) ⟨rng 0 0, k.map (⟨rng 0 0, ·⟩)⟩ v

private def dict (ks : Array String) : expr SourceRange :=
  .Dict (rng 0 0) ⟨rng 0 0, ks.map fun k => .some_expr (rng 0 0) (str k)⟩
    ⟨rng 0 0, ks.map fun _ => nm "v"⟩

/-- A call of the name `f` from byte `a` to byte `b`. -/
private def call (f : String) (args : Array (expr SourceRange)) (a b : Nat) : expr SourceRange :=
  .Call (rng a b) (nm f) ⟨rng a a, args⟩ ⟨rng a a, #[]⟩

-- Plain arguments count as themselves, and a starred list display as its elements.
#guard callShape #[nm "x", star (list #[nm "a", nm "b"])] #[] == (3, false, [])
-- A starred name may hold any number of values, and a `**` any names, unless it is a dict
-- display with string keys.
#guard callShape #[nm "x", star (nm "ys"), nm "z"] #[kw (some "k") (nm "v")] ==
  (1, true, [some "k"])
#guard callShape #[] #[kw none (dict #["a", "b"])] == (0, false, [some "a", some "b"])
#guard callShape #[] #[kw none (nm "d")] == (0, false, [none])
-- A starred display that itself holds a starred element counts as unknown.
#guard callShape #[star (list #[star (nm "ys")])] #[] == (0, true, [])

-- `getattr(o, "a")`, `getattr(o, "a", d)` and `hasattr(o, "a")` read `o.a` in their own forms; a
-- call with a computed name makes no read.
#guard
  let ns : Array StrataPython.Admission.Node := #[.expr (call "getattr" #[nm "o", str "a"] 0 10),
    .expr (call "getattr" #[nm "o", str "a", nm "d"] 20 30),
    .expr (call "hasattr" #[nm "o", str "a"] 40 50),
    .expr (call "getattr" #[nm "o", nm "n"] 60 70)]
  let fs := readForms ns
  fs.get? (0, 10) == some .getattr && fs.get? (20, 30) == some .getattrDefault &&
    fs.get? (40, 50) == some .hasattr && (fs.get? (60, 70)).isNone

-- A format string field with the `!a` conversion, or with a nested field in its format spec, is
-- rejected as the same f-string field is; "{{" is a literal brace, and other conversions and specs
-- are admitted.
#guard formatFieldProblem? "{!a}" == some "the !a conversion of a format string field"
#guard formatFieldProblem? "x {0!a:>5}" == some "the !a conversion of a format string field"
#guard formatFieldProblem? "{:{}}" == some "a format spec with a nested replacement field"
#guard formatFieldProblem? "{x!r:>{w}}" == some "a format spec with a nested replacement field"
#guard formatFieldProblem? "{{!a}} {{:{{}}}}" == none
#guard formatFieldProblem? "{!r:>5} {x} {}" == none
#guard formatFieldProblem? "" == none

end StrataPython.Admission.MembersTest
