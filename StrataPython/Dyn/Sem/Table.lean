/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Rules.Comprehensions
public import StrataPython.Dyn.Sem.RuleTheorems
public import StrataDyn.Exec.CertModelProps
public import StrataDyn.Exec.EffectsProps
public import StrataDyn.Exec.CertTactic
public import StrataPython.Dyn.Sem.Rules.Values
public import StrataPython.Dyn.Sem.Rules.Ops
public import StrataPython.Dyn.Sem.Rules.Containers
public import StrataPython.Dyn.Sem.Rules.Globals
public import StrataPython.Dyn.Sem.Rules.Closures
public import StrataPython.Dyn.Sem.Rules.Cells
public import StrataPython.Dyn.Sem.Rules.Calls
public import StrataPython.Dyn.Sem.Rules.Attrs
public import StrataPython.Dyn.Sem.Rules.Exceptions
public import StrataPython.Dyn.Sem.Rules.Iter
public import StrataPython.Dyn.Sem.Rules.Strings
public import StrataPython.Dyn.Sem.Contracts.Locations
public import StrataPython.Dyn.Sem.Contracts.Rules
public meta import StrataPython.Dyn.Env
public meta import StrataDyn.DDM

set_option autoImplicit false

/-!
# Python's table

`PySem` is the table of every rule of Python's environment, over the world `World`, and
`#dyn_coverage Py` lists each instruction of `Py.env` with its rule, and counts those that have
none.  The table's certificate, with the effects and accounts it is stated at, is in
`StrataPython/Dyn/Sem/TableCert.lean`, so that a module or an executable that only runs the table
doesn't wait for its proofs.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec

public section
-- The compiler specializes every piece's step machines into `py.call`'s implementation, which
-- takes more than the default budget.
set_option maxHeartbeats 1000000 in
#dyn_sem_table PySem for Py (world := World)
end

#dyn_coverage Py

@[expose] public section

/-- The tags of Python's types whose values hold no ref: `Value`, the comprehensions' accumulators
and `CellObj`. -/
def pyNoRef : List Ty :=
  [PySem.T.py.Value, PySem.T.py.ListAcc, PySem.T.py.SetAcc, PySem.T.py.DictAcc, PySem.T.py.CellObj]

/-- The tags of `PyLang` in `PySem`. -/
def pyTags (σ : Type) [Store σ] : @Tags σ _ ⟨PySem.interp σ⟩ :=
  letI : Decode σ := ⟨PySem.interp σ⟩
  ⟨⟨PySem.T.py.Value, rfl⟩, ⟨Ty.ref PySem.T.py.Value, rfl⟩,
    ⟨PySem.T.base.Except PySem.T.py.Value PySem.T.py.Value, rfl⟩, ⟨PySem.T.py.CellObj, rfl⟩,
    pyNoRef⟩

end

end StrataPython.Dyn.Sem
