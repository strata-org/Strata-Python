/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission
public import StrataPython.Dyn.PySpec.Check
public import StrataPython.Dyn.PySpec.Module
meta import StrataPython.Admission
meta import StrataPython.Dyn.PySpec.Check
meta import StrataPython.Dyn.PySpec.Module

/-! # Admission's mirrors of the PySpec models' lowering

The admission pass decides what the IR states about a model's values on its own copy of the
model table (`Model.buildTable`), with three mirrors of the lowering in
`StrataPython/Dyn/PySpec/`: `irReturnOpen` of `returnTypeTest`, `irFieldOpen` of `typeFact`, and
`modelNode` of `Table.resolve`. The tests build one model set into both tables, with a nested
class, a class that one module re-exports and another imports from it, and chains of type
aliases around the 16 that the lowering follows. They list each type or name on which a mirror and
the lowering disagree: on whether a return type gets no test, on whether a field's record stops
short, and on what a name stands for. `isNoneOnly` and `aliasesBeyond`, by which the rules call a
return type `None` alone or too deep in aliases, must give a type for which the lowering has no
return test. -/

namespace StrataPython.Admission.ModelMirrorTest

open StrataPython StrataPython.Specs StrataPython.Admission

/-- The type `module.name[args]`. -/
def ty (module name : String) (args : Array SpecType := #[]) : SpecType :=
  .ident .none { pythonModule := ModuleName.ofString! module, name } args

/-- The name `module.name`. -/
def ident (module name : String) : PythonIdent := { pythonModule := ModuleName.ofString! module, name }

def int : SpecType := ty "builtins" "int"
def str : SpecType := ty "builtins" "str"
def noneTy : SpecType := .noneType .none

/-- `List[...List[int]...]`, with `depth` lists. -/
def nestedLists : Nat → SpecType
  | 0 => int
  | n + 1 => ty "typing" "List" #[nestedLists n]

/-- The class `Inner`, which `C` nests. -/
def innerClass : ClassDef := { loc := .none, name := "Inner", methods := #[] }

/-- A class `name` with no members, and the nested classes `nested`. -/
def cls (name : String) (nested : Array ClassDef := #[]) : Signature :=
  .classDef { loc := .none, name, methods := #[], subclasses := nested }

/-- A type alias `name` with the definition `d`. -/
def alias (name : String) (d : SpecType) : Signature :=
  .typeDef { loc := .none, nameLoc := .none, name, definition := d }

/-- `from module import source as name`. -/
def importName (name module source : String) : Signature :=
  .externTypeDecl name (ident module source)

/-- The aliases `X0 = X1`, …, `X19 = X20` and `X20 = int`: `Xk` reaches `int` after `21 - k`
aliases. -/
def aliasChain : Array Signature :=
  (Array.range 20).map (fun k => alias s!"X{k}" (ty "lib" s!"X{k + 1}")) |>.push (alias "X20" int)

/-- The model set: `lib` with a class `C` and a nested class `Inner`, aliases and the chain;
`mid`, which imports `C` and `A` from `lib`; `top`, which imports `C` from `mid`; and `other`. -/
def inputs : Array (String × Array Signature) :=
  #[("lib", #[cls "C" #[innerClass], alias "A" (ty "lib" "C"), alias "N" noneTy,
      alias "ON" (ty "typing" "Optional" #[noneTy])] ++ aliasChain),
    ("mid", #[importName "C" "lib" "C", importName "A" "lib" "A"]),
    ("top", #[importName "C" "mid" "C"]),
    ("other", #[cls "D"])]

/-- Admission's table of `inputs`, or why it can't build it. -/
def admissionBuilt : Except (Array Model.TableError) Model.Table :=
  Model.buildTable (inputs.map fun (m, sigs) => { module := ModuleName.ofString! m, version := none, sigs })

/-- The lowering's table of `inputs`, or why it can't build it. -/
def loweringBuilt : Except (Array Dyn.PySpec.Rejection) Dyn.PySpec.Table :=
  Dyn.PySpec.buildTable (inputs.map fun (m, sigs) => { module := ModuleName.ofString! m, version := none, sigs })

-- Both tables build: from an empty table, both sides would agree on every type and name below.
#guard admissionBuilt matches .ok _
#guard loweringBuilt matches .ok _

def admissionTable : Model.Table := match admissionBuilt with | .ok t => t | .error _ => {}
def loweringTable : Dyn.PySpec.Table := match loweringBuilt with | .ok t => t | .error _ => {}

-- Both resolve the same modules without a model.
#guard irPreludeModules == Dyn.PySpec.preludeModules

/-- The types to check, each as a return type and as a field's type. -/
def types : Array SpecType :=
  #[int, str, noneTy, ty "builtins" "float", ty "builtins" "complex", ty "builtins" "bytes",
    ty "builtins" "bool", ty "builtins" "bytearray", ty "builtins" "dict" #[str, int],
    ty "builtins" "Exception", ty "builtins" "list" #[int], ty "builtins" "object",
    ty "builtins" "set" #[int], ty "typing" "List" #[int], ty "typing" "Dict" #[str, int],
    ty "typing" "Sequence" #[int], ty "typing" "Mapping" #[str, int],
    ty "typing" "MutableSequence" #[int], ty "typing" "MutableMapping" #[str, int],
    ty "typing" "Generator" #[int, noneTy, noneTy], ty "typing" "Iterator" #[int], ty "typing" "Any",
    ty "typing" "Optional" #[int], ty "typing" "Optional" #[noneTy], ty "re" "Pattern",
    ty "datetime" "datetime", ty "lib" "C", ty "lib" "Inner", ty "mid" "C", ty "top" "C",
    ty "lib" "A", ty "mid" "A", ty "lib" "N", ty "lib" "ON", ty "lib" "Nope", ty "other" "D",
    ty "nomodel" "E", .intLiteral .none 3, .stringLiteral .none "r",
    .typedDict .none #["a"] #[int] #[true], .union .none int noneTy,
    .union .none int (ty "typing" "Any"), .union .none (ty "lib" "C") (ty "datetime" "datetime"),
    .union .none noneTy (ty "lib" "N"), .union .none (.intLiteral .none 3) noneTy,
    .union .none (ty "top" "C") (ty "other" "D")] ++
  (#[0, 3, 4, 5, 6, 10, 20].map fun k => ty "lib" s!"X{k}") ++
  (#[14, 15, 16, 17].map nestedLists) ++
  #[ty "typing" "List" #[ty "lib" "X0"], ty "typing" "Dict" #[str, nestedLists 16]]

/-- Whether a type's record holds `{expr = "Type"}`, where `typeFact` stops short. -/
def stopsShort : Strata.Dyn.AttrValue → Bool
  | .const c => (c matches .str "Type")
  | .list vs => vs.attach.any fun ⟨v, _⟩ => stopsShort v
  | .record fs => fs.attach.any fun ⟨kv, _⟩ => stopsShort kv.2
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Array.sizeOf_lt_of_mem ‹_ ∈ vs›; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; cases kv; simp_all; omega)

-- The return test: `irReturnOpen` finds a reason exactly when `returnTypeTest` gives no test.
/-- info: [] -/
#guard_msgs in
#eval types.toList.filterMap fun t =>
  let mirror := (irReturnOpen admissionTable "r" t).isSome
  let lowering := (Dyn.PySpec.returnTypeTest loweringTable t .result).isNone
  if mirror == lowering then Option.none
  else some s!"{t}: irReturnOpen says open {mirror}, returnTypeTest gives no test {lowering}"

-- The record of a field's type: `irFieldOpen` finds a reason exactly when `typeFact` stops short.
/-- info: [] -/
#guard_msgs in
#eval types.toList.filterMap fun t =>
  let mirror := (irFieldOpen "f" irFactFuel t).isSome
  let lowering := stopsShort (Dyn.PySpec.typeFact loweringTable t)
  if mirror == lowering then Option.none
  else some s!"{t}: irFieldOpen says open {mirror}, typeFact stops short {lowering}"

-- A type that the rules call `None` alone, or too deep in aliases, gets no return test.
/-- info: [] -/
#guard_msgs in
#eval types.toList.filterMap fun t =>
  let noTest := (Dyn.PySpec.returnTypeTest loweringTable t .result).isNone
  if isNoneOnly admissionTable (irAliasFuel + 1) t && !noTest then some s!"{t}: None alone, but tested"
  else if aliasesBeyond admissionTable irAliasFuel t && !noTest then some s!"{t}: too deep, but tested"
  else Option.none

-- The rules call some of these types `None` alone and some too deep, so the test above checks both.
#guard types.any (isNoneOnly admissionTable (irAliasFuel + 1)) &&
  types.any (aliasesBeyond admissionTable irAliasFuel)

/-- What `modelNode` says that `id` names, in the lowering's terms. -/
def mirrorNode (id : PythonIdent) : String :=
  match modelNode admissionTable id (admissionTable.index.size + 1) with
  | some (.inl c) => s!"class {c}"
  | some (.inr _) => "alias"
  | Option.none => "nothing"

/-- What `Table.resolve` says that `id` names. -/
def loweringNode (id : PythonIdent) : String :=
  match loweringTable.resolve id with
  | some (.cls c) => s!"class {c.fullName}"
  | some (.alias _) => "alias"
  | _ => "nothing"

-- The lookup of a name: through imports, to a nested class, to an alias, and to nothing.
/-- info: [] -/
#guard_msgs in
#eval [ident "lib" "C", ident "lib" "Inner", ident "mid" "C", ident "top" "C", ident "lib" "A",
    ident "mid" "A", ident "lib" "N", ident "lib" "X0", ident "lib" "Nope", ident "mid" "Nope",
    ident "other" "D", ident "nomodel" "E"].filterMap fun id =>
  if mirrorNode id == loweringNode id then Option.none
  else some s!"{id}: modelNode gives {mirrorNode id}, Table.resolve gives {loweringNode id}"

-- The lookup reaches the class through both imports, and the nested class by its flattened name.
#guard mirrorNode (ident "top" "C") == "class lib.C" && mirrorNode (ident "lib" "Inner") == "class lib.C.Inner"

end StrataPython.Admission.ModelMirrorTest
