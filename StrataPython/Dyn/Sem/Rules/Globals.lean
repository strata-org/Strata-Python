/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataPython.Dyn.Sem.PyTypes

set_option autoImplicit false

/-!
# The module's namespace dict

`moduleDict` gives the namespace dict of a translated module: the dict of the module's table entry,
or, at the module's first `moduleDict`, a new empty dict, which it adds to the table with the
module's object.  A global's assignment is `setItem` on that dict, and `del` is `delItem`.
-/

namespace StrataPython.Dyn.Sem.Rules

open Strata.Dyn.Exec

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

@[dyn_sem Py.moduleDict] def moduleDict (module : String) : Sem ε E Value :=
  runTotalFree "py.moduleDict" #[] (PyReads.moduleDict (m := PyM σ .reads true) module)

end

end StrataPython.Dyn.Sem.Rules
