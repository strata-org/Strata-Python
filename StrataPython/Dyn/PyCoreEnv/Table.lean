/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.Rules
public meta import StrataPython.Dyn.PyCoreEnv
public meta import StrataDyn.DDM

set_option autoImplicit false

/-!
# The typed Python environment's table

`PyCoreSem` is the table of `PyCoreEnv`: `Py`'s rules (`StrataPython/Dyn/Sem/Rules/`) and the
typed operations' (`PyCoreEnv/Rules.lean`), over the Python semantics' world, so that a typed
module runs on the machine the translator's module runs on with `PySem`.  The table's
command reports the typed operations without a rule when it builds, `pyc.isFresh` and
`pyc.isInitialClass`, which only contracts apply and no run does;
`StrataPythonTestExtra/PyCoreRulesTest.lean` checks that they are the rows not executable.
-/

namespace StrataPython.Dyn

open Strata.Dyn.Exec

public section
-- The compiler specializes every piece's step machines into `py.call`'s implementation, which
-- takes more than the default budget.
set_option maxHeartbeats 1000000 in
#dyn_sem_table PyCoreSem for PyCoreEnv (world := Sem.World)
end

end StrataPython.Dyn
