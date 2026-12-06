/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Dyn.Sem.Modules.ModelClasses

set_option autoImplicit false

/-!
# The registry's facts

The facts of the models' classes' registry (`ModelClassDecl.all`, `ModelClasses.lean`), each by
evaluation: each class once (`ModelClassDecl.all_keys_nodup`), every model's class in a
declaration's tree registered with the metaclass and bases it has there
(`ModelClassDecl.all_closed`), and each declaration after its metaclass and bases
(`ModelClassDecl.all_ordered`).
-/

namespace StrataPython.Dyn.Sem.Modules

public section

/-- Each class of the registry once, by its key. -/
theorem ModelClassDecl.all_keys_nodup : (ModelClassDecl.all.toList.map (·.key)).Nodup := by
  decide

/-- **The registry is closed**: every model's class in the tree of a declaration, its own
metaclass and bases and theirs, is registered with the metaclass and bases it has there. -/
theorem ModelClassDecl.all_closed : ModelClassDecl.closedIn ModelClassDecl.all.toList = true := by
  decide

/-- Each declaration of the registry comes after its metaclass and bases. -/
theorem ModelClassDecl.all_ordered : ModelClassDecl.orderedIn [] ModelClassDecl.all.toList = true := by
  decide

end

end StrataPython.Dyn.Sem.Modules
