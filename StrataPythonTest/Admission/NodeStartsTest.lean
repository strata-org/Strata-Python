/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
meta import StrataPython.Admission

/-! # Tests of the pass's preconditions on node positions

The rules key names, import aliases and parameters by their start offsets, so `check` rejects a
module whose AST gives two of them one start (`sharedStarts`). CPython's parser never does; these
ASTs are built by hand, as a rewrite might build them. `check` also rejects a module whose source
text the AST's positions may not match (`sourceFormProblems`). `AdmissionSourceFormsTest` runs
the exporter on such texts.
-/

namespace StrataPython.Admission.NodeStartsTest

open StrataPython.Admission
open StrataDDM (SourceRange)
open StrataPython (stmt expr arguments)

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

/-- The messages of `sourceFormProblems` for the statements `ss` and the text `src`. -/
private def formProblems (src : String) (ss : Array (stmt SourceRange) := #[readLib (span 0 3)]) :
    List String :=
  (sourceFormProblems ss src).toList.map (·.2)

private def bareCR : String :=
  "a carriage return that no line feed follows: CPython ends a line there, but the AST's positions count lines only at line feeds"

private def cp1252 : String :=
  "the coding declaration cp1252: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8"

-- Line feeds, with or without a carriage return before them, a byte order mark, and an ASCII or
-- UTF-8 text with a coding declaration that decodes it as UTF-8 does, keep the positions.
#guard formProblems "lib\nx = 1\n" == []
#guard formProblems "\uFEFFlib\n" == []
#guard formProblems "lib\r\nx = 1\r\n" == []
#guard formProblems "# -*- coding: utf-8 -*-\nlib = 'é'\n" == []
#guard formProblems "# coding=UTF_8\nlib = 'é'\n" == []
#guard formProblems "# coding: latin-1\nlib\n" == []
#guard formProblems "#!/usr/bin/env python3\n# vim: set fileencoding=ascii :\nlib\n" == []
-- A module with no statements needs no text.
#guard formProblems "" (ss := #[]) == []
-- A missing text, a carriage return without a line feed, and a declaration of an encoding that may
-- decode the text otherwise don't.
#guard formProblems "" ==
  ["the module comes without its source text, so the pass can't check the AST's positions"]
#guard (sourceFormProblems #[] "lib\rx = 1\n").toList.map (fun (r, m) => (r.start.byteIdx, m)) ==
  [(3, bareCR)]
#guard formProblems "lib\r" == [bareCR]
#guard formProblems "# coding: latin-1\nlib = 'é'\n" ==
  ["the coding declaration latin-1: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8"]
#guard formProblems "# coding: utf-7\nlib\n" ==
  ["the coding declaration utf-7: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8"]
-- A declaration on the third line is no declaration.
#guard formProblems "lib\nlib\n# coding: utf-7\n" == []
-- A declaration on the second line counts too.
#guard formProblems "#!/usr/bin/env python3\n# coding: latin-1\nlib = 'é'\n" ==
  ["the coding declaration latin-1: CPython decodes the module with it, but the AST's columns count the bytes of its text as UTF-8"]
-- CPython 3.12 reads no declaration after code, in a string, or on the second line after code; a
-- declaration on the first line decides, also one of UTF-8.
#guard formProblems "print(\"# coding: cp1252\")\nlib\n" == []
#guard formProblems "x = 1  # coding: cp1252\nlib\n" == []
#guard formProblems "x = 1\n# coding: cp1252\nlib\n" == []
#guard formProblems "# coding: utf-8\n# coding: cp1252\nlib\n" == []
-- It reads the second line after a blank line or a comment, also with a carriage return before the
-- line feed, and a declaration after spaces, tabs or form feeds, or after a byte order mark.
#guard formProblems "\n# coding: cp1252\nlib\n" == [cp1252]
#guard formProblems "\r\n# coding: cp1252\r\nlib\r\n" == [cp1252]
#guard formProblems " \t\x0c\n# coding: cp1252\nlib\n" == [cp1252]
#guard formProblems "# vim: set fileencoding=cp1252 :\nlib\n" == [cp1252]
#guard formProblems " \t\x0c# coding: cp1252\nlib\n" == [cp1252]
#guard formProblems "\uFEFF# coding: cp1252\nlib\n" == [cp1252]
#guard codingName? "# -*- coding: latin-1 -*-" == some "latin-1"
-- The first name of the line counts, and `coding` with no name after it is skipped.
#guard codingName? "# coding= cp1252 and coding:utf-8" == some "cp1252"
#guard codingName? "# coding: , coding:\tutf-8" == some "utf-8"
#guard codingName? "#codingcoding=x.y_z-1" == some "x.y_z-1"
-- `#` must be the line's first character other than spaces, tabs and form feeds, and `coding` must
-- be followed by `:` or `=` at once.
#guard codingName? "x = 1  # coding= cp1252" == none
#guard codingName? "\x0b# coding: cp1252" == none
#guard codingName? "coding: latin-1" == none
#guard codingName? "# coding : latin-1" == none
#guard codingName? "# coding: " == none
#guard blankOrComment "" && blankOrComment " \t\x0c" && blankOrComment "\r" &&
  blankOrComment "  # vim" && !blankOrComment "x = 1" && !blankOrComment "\"\"\"doc"
#guard declaredEncoding "UTF-8-SIG" == some true && declaredEncoding "iso_8859_1" == some false &&
  declaredEncoding "cp1252" == none

end StrataPython.Admission.NodeStartsTest
