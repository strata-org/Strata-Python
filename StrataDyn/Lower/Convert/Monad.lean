/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Builders
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The conversion's monad

The monad the conversion runs in (`M`): it reads the site it converts, and refuses there
(`fail`, `located`, `labelOr`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- The fold: where it is. -/
abbrev M := ReaderT Lower.Site (Except Error)

def fail {β : Type} (reason : Reason) : M β := do
  let site ← read
  throw { function := site.function, point := site.point, reason }

/-- `act`, its refusals at the point `count` of the block `label`, in any monad that reads the
site. -/
def located {m : Type → Type} [MonadWithReaderOf Lower.Site m] {β : Type} (label : Label)
    (count : Nat) (act : m β) : m β :=
  withTheReader Lower.Site (fun site => { site with point := some ⟨label, count⟩ }) act

/-- The value a lookup of `what` found, else the refusal the fold cannot meet: it looks up only the
positions and keys its own reading made. -/
def found {β : Type} (what : String) (o : Option β) : M β :=
  match o with
  | some x => pure x
  | none => fail (.internal s!"a lookup of {what} out of range")

/-- The label `label?` gives, else the refusal a module at the boundary cannot have. -/
def labelOr (label? : Option String) : M String :=
  match label? with
  | some l => pure l
  | none => fail (.internal "a statement has no site")

end Convert

end

end Strata.Dyn
