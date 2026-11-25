/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Admission
meta import StrataPythonTest.Util.Python

/-! # The MROs of PySpec model classes, checked against CPython 3.12

`StrataPython/Admission/ModelMro.lean` computes CPython's MRO of a model class from the model's
bases and from `stdBases`, the bases of standard-library classes. This test runs CPython 3.12 on:
- every class of `stdBases`, whose `__bases__` must be the table's;
- small model sets: `X(a)`, `W`, `Y(X, W, b)`, `V(c)` and `Z(Y, V)`, for every choice of the
  standard-library bases `a`, `b` and `c` among `object`, `Exception`, `ValueError`, `OSError`
  and `dict`. Each class's MRO must be CPython's, or none where CPython can't order its bases.
  A class that CPython can't create for another reason, an instance lay-out conflict, is
  skipped: no library has one.
The test needs Python 3.12, as `findPython3` finds it; `SKIP_PYTHON_TESTS=1` skips it.
-/

namespace StrataPython.ModelMroTest

open StrataPython.Specs
open StrataPython.Admission.Model

/-- The standard-library bases of the model sets. -/
private meta def stdChoices : List String :=
  ["builtins.object", "builtins.Exception", "builtins.ValueError", "builtins.OSError", "builtins.dict"]

/-- The class `n` of module `m`, with the bases `bs` (full names). -/
private meta def cdef (n : String) (bs : List String) : ClassDef :=
  { loc := .none, name := n, methods := #[], bases := (bs.filter (· != "builtins.object")).toArray.map fun b =>
      (StrataPython.PythonIdent.ofString b).getD default }

/-- A model set: each class with its bases, in declaration order. -/
private meta def modelSet (a b c : String) : List (String × List String) :=
  [("X", [a]), ("W", []), ("Y", ["m.X", "m.W", b]), ("V", [c]), ("Z", ["m.Y", "m.V"])]

/-- The MRO that the pass computes for each class of `classes`, as full names, or `none`. -/
private meta def passMros (classes : List (String × List String)) : List (Option (List String)) :=
  let sigs := classes.toArray.map fun (n, bs) => Signature.classDef (cdef n bs)
  match buildTable #[{ module := StrataPython.ModuleName.ofString! "m", version := none, sigs }] with
  | .error _ => classes.map fun _ => none
  | .ok t =>
    let info := StrataPython.Admission.Model.admissionInfo t
    classes.map fun (n, _) => (info.mroOf (.model "m" #[n])).map fun mro => mro.toList.map fun
      | .model mm pp => s!"{mm}.{".".intercalate pp.toList}"
      | .std s => s

/-- A Python program that creates `classes` in turn and prints each class's MRO, on one line
each: `none` where CPython can't order the class's bases, and `skip` where CPython can't create
it for another reason, an instance lay-out conflict (as of `dict` and `Exception`), or where a
base wasn't created. A library can't have such a class, so the faithful-model assumption
excludes it. -/
private meta def pyProgram (classes : List (String × List String)) : String :=
  let pyName (b : String) := if b.startsWith "m." then (b.drop 2).toString
    else (b.drop "builtins.".length).toString
  let defs := classes.map fun (n, bs) =>
    let bases := (bs.filter (· != "builtins.object")).map pyName
    s!"try:\n    {n} = type('{n}', ({", ".intercalate bases}{if bases.length == 1 then "," else ""}), \{'__module__': 'm'})\n" ++
    s!"    print(' '.join(full(k) for k in {n}.__mro__))\nexcept TypeError as e:\n" ++
    "    print('skip' if 'lay-out' in str(e) else 'none')\nexcept NameError:\n    print('skip')"
  "def full(c):\n    return f'{c.__module__}.{c.__qualname__}'\n" ++ "\n".intercalate defs ++ "\n"

private meta def runAll : IO Unit := do
  if let some skip ← IO.getEnv "SKIP_PYTHON_TESTS" then
    if !skip.isEmpty then return
  let python ← findPython3 (minVersion := 12) (maxVersion := 12)
  let run (code : String) : IO String := do
    let out ← IO.Process.output { cmd := python.toString, args := #["-I", "-c", code] }
    unless out.exitCode == 0 do throw <| IO.userError s!"CPython failed: {out.stderr}"
    return out.stdout.trimAscii.toString
  let mut fails : Array String := #[]
  -- `stdBases` is CPython's `__bases__`.
  let entries := stdBases.toList
  let check := "import builtins, typing, abc, collections.abc\n" ++
    "def full(c):\n    return f'{c.__module__}.{c.__qualname__}'\n" ++
    "def get(n):\n    m, _, k = n.rpartition('.')\n    return getattr(__import__(m, fromlist=['_']), k)\n" ++
    "\n".intercalate (entries.map fun (n, _) => s!"print(' '.join(full(b) for b in get('{n}').__bases__))") ++ "\n"
  let lines := (← run check).splitOn "\n"
  for ((n, bs), line) in entries.zip lines do
    let cpy := (line.splitOn " ").filter (!·.isEmpty)
    unless cpy == bs.toList do
      fails := fails.push s!"stdBases has {bs} for {n}, CPython {cpy}"
  -- The MROs of the model sets.
  for a in stdChoices do
    for b in stdChoices do
      for c in stdChoices do
        let classes := modelSet a b c
        let ours := passMros classes
        let out ← run (pyProgram classes)
        for ((n, _), (mine, l)) in classes.zip (ours.zip (out.splitOn "\n")) do
          let l := l.trimAscii.toString
          if l == "skip" then continue
          let theirs := if l == "none" then none else some ((l.splitOn " ").filter (!·.isEmpty))
          unless mine == theirs do
            fails := fails.push s!"{a} {b} {c}: the pass gives {mine} for {n}, CPython {theirs}"
  unless fails.isEmpty do
    throw <| IO.userError ("\n".intercalate fails.toList)

#guard_msgs in
#eval runAll

end StrataPython.ModelMroTest
