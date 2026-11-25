/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDyn.Attr
public import Std.Data.HashMap

/-! # Facts that another pass states about a Python module

The admission pass states facts about a module, and the translator copies them into the
attributes of what it emits (docs/PythonToDyn.md, "Facts"). A fact is keyed by the source
range of what it is about, as byte offsets: an expression's goes on the instruction that defines
its value, a class statement's on the class body's function, and the module's on the module body's
function. The facts are hints: nothing in the translator relies on them.
-/

namespace StrataPython.Dyn

open Strata.Dyn

public section

/-- The facts about a module, keyed by source ranges as `(start, stop)` byte offsets. -/
structure Facts where
  /-- The attributes of the module body's function. -/
  module : Array Attr := #[]
  /-- The attributes of a class body's function, by its class statement. -/
  classes : Std.HashMap (Nat × Nat) (Array Attr) := {}
  /-- The attributes of the instruction that defines an expression's value, by the expression's
  range and its `ast` class (`Shape.exprKind`), since two expressions may have the same range. -/
  exprs : Std.HashMap (Nat × Nat × String) (Array Attr) := {}
  deriving Inhabited

/-- The key `py.<parts>`, e.g. `py.hint.tags` for `["hint", "tags"]`. -/
def Facts.key (parts : List String) : Name :=
  parts.foldl Name.str (Name.base.str "py")

end

end StrataPython.Dyn
