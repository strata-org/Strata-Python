/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.TableCert
import all StrataPython.Dyn.PyCoreEnv.TableCert
import all StrataPython.Dyn.Sem.TableCert
meta import Lean.Elab.Command
meta import Lean.DocString

set_option autoImplicit false

/-!
# The typed operations' rules stay within `writes`

`#py_rule_theorems` gives each typed operation's rule that is not a pure function its theorem
(`PyCoreEnv/TableCert.lean`): a runner (`pyc.dictSet`), rules proved from their parts (`pyc.asList`,
a runner and a downcast, and `pyc.dictGetTotal`, a total form), and a looping rule (`pyc.listComp`).
Their docstrings name the level they are proved at, `writes`, not the operation's declared effect
(`pyc.listIter` is declared `pure`, `pyc.listLen` `reads`). The docstrings for Python's table
refer to the declared effect instead. The inherited Python and Base bounds use no axioms beyond
the standard ones.
-/

namespace StrataPython.Dyn.PyCoreEnvCertTest

open Strata.Dyn.Exec StrataPython.Dyn StrataPython.Dyn.Sem

example : ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.pyc.dictSet := PyCoreSem.ok.pyc.dictSet
example : ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.pyc.asList := PyCoreSem.ok.pyc.asList
example : ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.pyc.dictGetTotal :=
  PyCoreSem.ok.pyc.dictGetTotal
example : ImplWithin PyCoreSem.interp .writes PyCoreSem.impl.pyc.listComp :=
  PyCoreSem.ok.pyc.listComp

/-- The docstring of the declaration `n`, which `import all` loads. -/
private meta def docOf (n : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  match ← Lean.findDocString? (← Lean.getEnv) n with
  | some d => Lean.logInfo d.trimAscii.toString
  | none => Lean.logInfo "no docstring"

/-- info: The rule of `pyc.listIter` stays within `writes`. -/
#guard_msgs in
#eval docOf ``PyCoreSem.ok.pyc.listIter
/-- info: The rule of `pyc.listLen` satisfies every spec that has the laws, and stays within `writes`. -/
#guard_msgs in
#eval docOf ``PyCoreSem.implOK.pyc.listLen

/-- info: The rule of `py.not` stays within its declared effect. -/
#guard_msgs in
#eval docOf ``PySem.ok.py.not
/-- info: The rule of `py.not` satisfies every spec that has the laws, and stays within its declared effect. -/
#guard_msgs in
#eval docOf ``PySem.implOK.py.not

/-! ## Trust base of the inherited bounds -/

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.py.compIf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.py.compIf

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.py.compAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.py.compAppend

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.py.pushExcInfo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.py.pushExcInfo

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.py.popExcept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.py.popExcept

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.py.pushPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.py.pushPending

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.branch

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.jump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.jump

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.unreachable

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.old

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.cellLoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.cellLoc

/-- info: 'StrataPython.Dyn.PyCoreSem.ok.base.loopInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PyCoreSem.ok.base.loopInvariant

end StrataPython.Dyn.PyCoreEnvCertTest
