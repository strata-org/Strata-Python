/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
import StrataPython.Dyn.PyCoreEnv.Rows
-- The lookup: the rows, and the modules that declare the operations' names.
import all StrataPython.Dyn.PyCoreEnv.RowsDefs
import all StrataDyn.Base
import all StrataDyn.Env
import all StrataPython.Dyn.Env
import all StrataPython.Dyn.PyCoreEnv
-- The class names: `List.splitOn`, and `String.intercalate` for a model's.
import all Init.Data.List.SplitOn.Basic
import all Init.Data.String.Defs

set_option autoImplicit false

/-!
# The typed operations' lookup and class names, by the kernel

A proof about a typed module evaluates which operation a name selects (`Operation.ofName?`) and
which class a string names (`ClassName.parse`) by `Eq.refl`, which only the kernel checks.  It
can where it imports their bodies, as this module does: an ordinary import of
`PyCoreEnv/Rows.lean` exposes neither the rows nor the operations' names, and Lean's own
`List.splitOn` and `String.intercalate` are not exposed either.  Each `import all` above is one
that some example below needs.
-/

namespace StrataPython.Dyn.PyCoreEnvKernelTest

open Strata.Dyn
open StrataPython.Dyn.PyCoreEnv

-- A name that selects an operation, and one that selects none, which the scan compares with
-- every row's.
example : Operation.ofName? (.str (.str .base "pyc") "isFresh") = some .isFresh := by
  dyn_kernel_rfl
example : Operation.ofName? (.str .base "absent") = none := by dyn_kernel_rfl

-- A builtin's class, a model's, and a name with an empty part, which names none.
example : ClassName.parse "int" = some (.builtin "int") := by dyn_kernel_rfl
example : ClassName.parse "botocore.client.EC2" = some (.model "botocore.client" "EC2") := by
  dyn_kernel_rfl
example : ClassName.parse "a..b" = none := by dyn_kernel_rfl

end StrataPython.Dyn.PyCoreEnvKernelTest
