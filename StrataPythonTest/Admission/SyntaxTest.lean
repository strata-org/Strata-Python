/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Syntax
meta import StrataPython.Admission.Syntax

/-! # Tests of the syntax classifiers

`StrataPython/Admission/SyntaxProps.lean` proves which numbers the classifiers admit; these tests
pin the messages of their rejections. A t-string, which CPython 3.12's parser refuses, gets its
tests here, and so do an AST whose nodes share one source range and a starred `del` target, which
the parser never gives.
The admission tests `r167_unmodelled_syntax`, `r171_surrogate_constant` and
`r174_percent_no_field` cover the other constructs.
-/

namespace StrataPython.Admission.SyntaxTest

open StrataPython.Admission
open StrataDDM (SourceRange)

private def sr : SourceRange := SourceRange.none

/-- The number `n` as the AST spells it. -/
private def num (n : Int) : StrataPython.int SourceRange :=
  if n < 0 then .IntNeg sr ⟨sr, n.natAbs⟩ else .IntPos sr ⟨sr, n.toNat⟩

private def name (x : String) : StrataPython.expr SourceRange :=
  .Name sr ⟨sr, x⟩ (.Load sr)

#guard classifyConversion (num 97) == some "the !a conversion of an f-string field"
#guard classifyConversion (num 100) == some "an f-string conversion 100"
#guard classifyComprehension (.mk_comprehension sr (name "x") (name "x") ⟨sr, #[]⟩ (num 2)) ==
  some "a comprehension with the async flag 2"
#guard classifyStmt (.ImportFrom sr ⟨sr, some ⟨sr, "m"⟩⟩ ⟨sr, #[]⟩ ⟨sr, some (num (-1))⟩) ==
  some "an import with the level -1"
#guard classifyStmt (.AnnAssign sr (name "x") (name "int") ⟨sr, none⟩ (num 2)) ==
  some "an annotated assignment with the simple flag 2"

-- A t-string is rejected, whatever it holds.
#guard classifyExpr .other (.TemplateStr sr ⟨sr, #[]⟩) == some "a t-string"
#guard classifyExpr .starOk (.TemplateStr sr ⟨sr, #[name "x"]⟩) == some "a t-string"

-- A `%` format with a literal format string.
#guard classifyPercent "%(a)s" (name "d") == some "a % format with a %(name) field"
#guard classifyPercent "abc" (name "xs") == some "a % format without a positional field whose right operand isn't a tuple display, which CPython reads as a mapping"
#guard classifyPercent "100%%" (name "xs") == classifyPercent "abc" (name "xs")
#guard classifyPercent "abc" (.Tuple sr ⟨sr, #[]⟩ (.Load sr)) == none
#guard classifyPercent "%s and %5.2f" (name "xs") == none
#guard classifyPercent "abc%" (name "xs") == none
#guard classifyPercent "%a" (name "x") == some "the %a conversion of a % format field"
#guard classifyPercent "%s and %-5a" (.Tuple sr ⟨sr, #[]⟩ (.Load sr)) ==
  classifyPercent "%a" (name "x")

-- The `a` conversion after a field's flags, width, precision and length modifier, and look-alikes.
#guard hasAsciiField "%a" && hasAsciiField "x %-5a" && hasAsciiField "%s %a"
#guard hasAsciiField "%#08.3la"
#guard !hasAsciiField "%s" && !hasAsciiField "%%a" && !hasAsciiField "100%"
#guard !hasAsciiField "%5.2f and %r"

-- The export's spellings of a lone surrogate, and their look-alikes.
#guard hasSurrogateEscape "\\ud800" && hasSurrogateEscape "a\\uDFFFb" && hasSurrogateEscape "\\U0000d9ab"
#guard !hasSurrogateEscape "\\u00e9" && !hasSurrogateEscape "\\ud7ff" && !hasSurrogateEscape "\\ud80"
#guard !hasSurrogateEscape "ud800"

-- `checkSyntax` gives each expression its parent's position, also when nodes share a range:
-- `d[*i]` is rejected and `f(*xs)` admitted.
private def starredIndex : StrataPython.stmt SourceRange :=
  .Expr sr (.Subscript sr (name "d")
    (.Tuple sr ⟨sr, #[.Starred sr (name "i") (.Load sr)]⟩ (.Load sr)) (.Load sr))
private def starredCall : StrataPython.stmt SourceRange :=
  .Expr sr (.Call sr (name "f") ⟨sr, #[.Starred sr (name "xs") (.Load sr)]⟩ ⟨sr, #[]⟩)

/-- The rule and the message of each rejection of `ss`. -/
private def rejections (ss : Array (StrataPython.stmt SourceRange)) : List (String × String) :=
  (checkSyntax "m" ss).toList.map fun r => (r.rule.id, r.message)

#guard rejections #[starredIndex] ==
  [("unmodelled-syntax", "* other than in a call's arguments, an element of a list, tuple or set display that isn't a subscript's index, or an element of an assignment target")]
#guard rejections #[starredCall] == []
#guard rejections #[starredIndex, starredCall] == rejections #[starredIndex]

-- A starred element of a `del` target, which CPython 3.12's parser refuses ("cannot delete
-- starred"), is rejected in a tuple and in a list, also nested, whatever the context of the
-- starred node, which only an AST that doesn't come from the parser can get wrong: `del (*a, b)`,
-- `del [*a]`, `del (b, [*a])`. `del a, b` is admitted.
private def delStarred (ctx : StrataPython.expr_context SourceRange)
    (wrap : Array (StrataPython.expr SourceRange) → StrataPython.expr SourceRange) :
    StrataPython.stmt SourceRange :=
  .Delete sr ⟨sr, #[wrap #[.Starred sr (.Name sr ⟨sr, "a"⟩ (.Del sr)) ctx,
    .Name sr ⟨sr, "b"⟩ (.Del sr)]]⟩

#guard [StrataPython.expr_context.Del sr, .Store sr, .Load sr].all fun ctx =>
  rejections #[delStarred ctx fun es => .Tuple sr ⟨sr, es⟩ (.Del sr)] ==
    [("unmodelled-syntax", "a starred element of a del target")] &&
  rejections #[delStarred ctx fun es => .List sr ⟨sr, es⟩ (.Del sr)] ==
    [("unmodelled-syntax", "a starred element of a del target")] &&
  rejections #[delStarred ctx fun es =>
    .Tuple sr ⟨sr, #[name "c", .List sr ⟨sr, es⟩ (.Del sr)]⟩ (.Del sr)] ==
    [("unmodelled-syntax", "a starred element of a del target")]
#guard rejections #[.Delete sr ⟨sr, #[.Name sr ⟨sr, "a"⟩ (.Del sr), .Name sr ⟨sr, "b"⟩ (.Del sr)]⟩] == []

end StrataPython.Admission.SyntaxTest
