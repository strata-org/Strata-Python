/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
meta import StrataPython.Admission

/-! # Tests of the pass's precondition on node positions (`sharedStarts`)

The rules key names, import aliases and parameters by their start offsets, so `check` rejects a
module whose AST gives two of them one start. CPython's parser never does; these ASTs are built by
hand, as a rewrite might build them.
-/

namespace StrataPython.Admission.NodeStartsTest

open StrataPython.Admission
open StrataDDM (SourceRange)
open StrataPython (stmt expr)

/-- The range from byte `a` to byte `b`. -/
private def span (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

/-- `import lib`, whose alias has the range `r`. -/
private def importLib (r : SourceRange) : stmt SourceRange :=
  .Import (span 0 10) ⟨span 0 10, #[.mk_alias r ⟨r, "lib"⟩ ⟨r, none⟩]⟩

/-- The expression statement `lib`, a read of the name at the range `r`. -/
private def readLib (r : SourceRange) : stmt SourceRange :=
  .Expr r (.Name r ⟨r, "lib"⟩ (.Load r))

/-- The rejections of the one module `m` with the statements `ss`, by rule and message. -/
private def rejections (ss : Array (stmt SourceRange)) : List (String × String) :=
  (check #[{ name := "m", stmts := ss }]).rejections.toList.map fun r => (r.rule.id, r.message)

private def shared : String × String :=
  ("unmodelled-syntax", "the AST has two nodes at one source position, which the pass can't tell apart")

-- A zero-width import alias at byte 11, where a later read of `lib` starts, is rejected.
#guard sharedStarts (AstWalk.nodes #[importLib (span 11 11), readLib (span 11 14)]) == #[span 11 14]
#guard (rejections #[importLib (span 11 11), readLib (span 11 14)]).contains shared
-- With the positions that CPython's parser gives, the alias at bytes 7 to 10, it isn't.
#guard (sharedStarts (AstWalk.nodes #[importLib (span 7 10), readLib (span 11 14)])).isEmpty
#guard !(rejections #[importLib (span 7 10), readLib (span 11 14)]).contains shared
-- Two reads at one start are rejected too, and so are a parameter and a read at one start.
#guard sharedStarts (AstWalk.nodes #[readLib (span 3 6), readLib (span 3 6)]) == #[span 3 6]
#guard sharedStarts (AstWalk.nodes #[.Expr (span 0 20) (.Lambda (span 0 20)
    (.mk_arguments (span 7 8) ⟨span 7 8, #[]⟩ ⟨span 7 8, #[.mk_arg (span 7 8) ⟨span 7 8, "x"⟩ ⟨span 7 8, none⟩ ⟨span 7 8, none⟩]⟩
      ⟨span 7 8, none⟩ ⟨span 7 8, #[]⟩ ⟨span 7 8, #[]⟩ ⟨span 7 8, none⟩ ⟨span 7 8, #[]⟩)
    (.Name (span 7 8) ⟨span 7 8, "x"⟩ (.Load (span 7 8))))]) == #[span 7 8]

-- Two class statements at one start are rejected: the class rules key a class by its start.
private def classAt (r : SourceRange) : stmt SourceRange :=
  .ClassDef r ⟨r, "C"⟩ ⟨r, #[]⟩ ⟨r, #[]⟩ ⟨r, #[.Pass r]⟩ ⟨r, #[]⟩ ⟨r, #[]⟩
#guard sharedStarts (AstWalk.nodes #[classAt (span 0 9), classAt (span 0 9)]) == #[span 0 9]
#guard (rejections #[classAt (span 0 9), classAt (span 0 9)]).contains shared
#guard (sharedStarts (AstWalk.nodes #[classAt (span 0 9), classAt (span 10 19)])).isEmpty

end StrataPython.Admission.NodeStartsTest
