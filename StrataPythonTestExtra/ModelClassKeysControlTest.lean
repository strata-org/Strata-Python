/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataPythonTest.Dyn.Sem.ModelStartClassesTest
meta import StrataPythonTest.Util.Python

/-! # Two class keys, one SDK class: what the set's writer's duty excludes

Where a run's model modules list SDK classes, two listed class keys do not denote one SDK class
object (no key re-exports another's class), a duty of the set's writer (`RunModels`) that the
semantics can't check. A standing control of what it excludes: the set of `ModelStartClassesTest`
starts, and an SDK that re-exports one class under both keys breaks the writer's duty. With
`botocore.client.DynamoDB` bound to the class of `botocore.client.EC2`, CPython says that an object
of the one key's class is of the other's, where the typed class test, which makes a class per key,
says it is not: `pyc.typeIs` of an instance of the run's `DynamoDB` against `EC2`, from the start's
world of `ModelStartClassesTest`. It needs Python. -/

namespace StrataPython.ModelClassKeysControlTest

open StrataPython.Dyn.Sem.ModelStartClassesTest
open Strata.Dyn StrataPython.Dyn StrataPython.Dyn.Sem

/-- The re-export, in CPython: `DynamoDB` bound to `EC2`'s class, and whether an object of the one
key's class is of the other's. -/
private meta def reexport : String := "import types
client = types.ModuleType('botocore.client')
client.EC2 = type('EC2', (), {'__module__': 'botocore.client'})
client.DynamoDB = client.EC2
print(type(client.DynamoDB()) is client.EC2)
"

/-- info: CPython, under the re-export: True
the typed class test: False -/
#guard_msgs in
#eval withPython fun python => do
  let out ← IO.Process.output { cmd := python.toString, args := #["-c", reexport] }
  IO.println s!"CPython, under the re-export: {out.stdout.replace "\n" ""}"
  match ← instances with
  | .error e => IO.println e
  | .ok (w, _, d, _) => IO.println s!"the typed class test: {← runProbe w "ec2" (.obj d) .none}"

end StrataPython.ModelClassKeysControlTest
