/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Scope
import all StrataPython.Dyn.Scope

set_option autoImplicit false

/-!
# The scope pass's walk of a statement without a body

## Main theorems

* `PyScope.compiledStmt_walksWhole`: on a statement without a body or an annotation,
  `compiledStmt` gives the nodes that `AstWalk.walkStmt` gives.

Definitions a reader needs: `PyScope.walksWhole`, which says which statements those are.
-/

@[expose] public section

namespace StrataPython.Dyn.PyScope

open StrataDDM (SourceRange)
open StrataPython (stmt)

/-- Whether `compiledStmt` walks a statement whole, with `AstWalk.walkStmt`: the statements
without a body or an annotation, which its last case lists. -/
def walksWhole : stmt SourceRange → Bool
  | .Return .. | .Delete .. | .Assign .. | .TypeAlias .. | .AugAssign .. | .Raise .. | .Assert ..
  | .Expr .. | .Import .. | .ImportFrom .. | .Global .. | .Nonlocal .. | .Pass _ | .Break _
  | .Continue _ => true
  | _ => false

/-- On a statement without a body or an annotation (`walksWhole`), `compiledStmt` appends to
`acc` the nodes that `AstWalk.walkStmt` appends: the statement and its nodes, each once. By cases
on the statement. -/
theorem compiledStmt_walksWhole (future fn : Bool) (acc : Array (AstWalk.Node SourceRange))
    (s : stmt SourceRange) (h : walksWhole s = true) :
    compiledStmt future fn acc s = AstWalk.walkStmt acc s := by
  rw [compiledStmt.eq_def]
  cases s <;> simp_all [walksWhole]

end StrataPython.Dyn.PyScope

end
