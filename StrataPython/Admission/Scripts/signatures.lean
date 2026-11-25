/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
CLI: admissionSignatures

Prints the signatures of the admission pass's list of builtins, one line per admitted form: the key (`sum`, `ValueError`, `property.setter` or `json.loads`), its
parameters as `name:kind:required|optional`, separated by commas, whether it takes `*args` and
`**kwargs`, and whether the forms are only some of CPython's (`narrower`). The gate
`StrataPython/Admission/PyLateV0/harness/gates/admission_signatures.py` checks them against
CPython 3.12's.
-/
import StrataPython.Admission.Builtins

open StrataPython.Admission

def kindText : ParamKind → String
  | .positionalOnly => "positionalOnly"
  | .positionalOrKeyword => "positionalOrKeyword"
  | .keywordOnly => "keywordOnly"

def line (key : String) (s : CallSignature) (narrower : Bool) : String :=
  let params := ",".intercalate (s.params.map fun p =>
    s!"{p.name}:{kindText p.kind}:{if p.required then "required" else "optional"}")
  s!"{key}\t{params}\t{s.varPos}\t{s.varKw}\t{narrower}"

def main : IO Unit := do
  for c in admittedFunctions ++ admittedCallableClasses do
    for s in c.signatures do IO.println (line c.name s c.narrower)
  for m in admittedMethods do
    IO.println (line s!"{m.owner}.{m.name}" m.signature false)
  for e in stdlibCallables do
    for s in e.signatures do IO.println (line s!"{e.module}.{e.name}" s e.narrower)
