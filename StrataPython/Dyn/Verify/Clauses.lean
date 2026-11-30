/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Runtime
public import StrataPython.Dyn.PySpec.Module
public import StrataDyn.Verify.RegionMatch
public import StrataDyn.Verify.Scan

set_option autoImplicit false

/-!
# The clause checks of a verify run

The claims of the properties of shape `deny` and `requires` rest on the shape of their clauses
(`StrataDyn/Verify/Claims.lean` in the StrataDyn package), so the run checks them on the model modules that reach the
lowering, the task's models and the generated modules, and records the result of each property in
the run (`RunResult.shapeChecks`). A clause's tag is its message's text before the first ":", when
that text is a tag of the profile (`Profile.tagOf?`).
- `deny`: every clause tagged with the property is a `requires`, not free, of an extern function,
  and its whole region is PySpec's region of `assert False, "<tag>: ..."` (`isDenyRegion`), up to
  the names of its values and blocks:
  ```
  entry():   %c = const false; %b = py.boolLit(%c); %t = py.truthy(%b) ^fail(); ret(%t)
  fail(%e):  %f = const false; ret(%f)
  ```
  which returns false in every state.
- `requires`: every clause tagged with the property is a `requires`, not free, of an extern function
  `M.f` of a model module `M` for which the property has a form `f`, and its whole region is the
  form's tagged region (`RegionMatch.clauseMatch`: parameters by position, constants literally, only
  the values and blocks that the region defines renamed); and every function `M.f` that has a form
  carries one. So a weaker clause that PySpec accepts, e.g. `assert True`, is refused, and so is a
  function without its clause.
A clause tagged with either kind of property anywhere else (an ensures, a free clause, a defined
function's clause) fails the check too. A failure names where the failing clause's module comes
from: a task model (reason "runtime-invalid") or a generated module (reason "internal").

The forms are the manifest's: for the k-th `requires` property, PySpec translates its forms text as
the module `_pyhard_forms_<k>`, and `formsOf` takes each function that the text defines with the
one requires of its translation whose message carries a tag; a form with any other number of
tagged clauses, or a tagged clause that isn't a requires, is refused, and so are two forms of one
name. The forms modules are never among the modules that the checks scan, so no form is compared
with itself. `readWithoutForm` refuses a read function of the manifest that has no form.

`ghostProblem` refuses a module that declares a ghost or whose constants name one.

Each check visits each clause once, and compares a clause with one form, so it is linear in the
modules' size.
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn

public section

@[expose] section

/-- A model module that reaches the lowering: its name, the module, and where it comes from. -/
structure ModelModule where
  name : String
  module : Module Py.env Info
  origin : ModuleOrigin

/-! ## The `deny` form -/

/-- Whether terminator `t` is `ret(v)`: a jump to the body's exit with the one value `v`. -/
def isRetOf (t : Terminator Py.env Info) (v : ValId) : Bool :=
  match t with
  | .apply _ r _ args succs regions =>
    r.name == (Base.jump.ref (e := Py.env)).name && args.isEmpty && regions.isEmpty &&
      succs.size == 1 && (succs[0]?.map fun k => k.label == Label.exit && k.args == #[v]).getD false

/-- Whether region `r` is PySpec's region of `assert False, "..."`, up to the names of its values
and blocks: its first block computes `py.truthy(py.boolLit(false))`, whose failure goes to its
second block, and returns it; its second block, which takes the exception, returns false. -/
def isDenyRegion (r : Region Py.env Info) : Bool :=
  match r.blocks.toList with
  | [b₀, b₁] =>
    b₀.params.isEmpty && b₁.params.size == 1 && b₀.label != b₁.label && b₁.label != Label.exit &&
    match b₀.instrs.toList, b₁.instrs.toList with
    | [.const _ c (.bool false), .apply _ x rB tB argsB succsB regsB,
       .apply _ y rT tT argsT succsT regsT], [.const _ f (.bool false)] =>
      rB.name == (Py.boolLit.ref (e := Py.env)).name && tB.args.isEmpty && argsB == #[c.id] &&
        succsB.isEmpty && regsB.isEmpty &&
      rT.name == (Py.truthy.ref (e := Py.env)).name && tT.args.isEmpty && argsT == #[x.id] &&
        regsT.isEmpty && succsT.size == 1 &&
        (succsT[0]?.map fun k => k.label == b₁.label && k.args.isEmpty).getD false &&
      isRetOf b₀.term y.id && isRetOf b₁.term f.id
    | _, _ => false
  | _ => false

/-! ## The `requires` forms -/

/-- A clause form: the function's parameters and the region of its one tagged requires. -/
structure Form where
  params : Array (ValDecl Py.env)
  region : Region Py.env Info

/-- The forms of a `requires` property with tag `tag`, by function name, from the translation `m`
of its forms module `mname`, whose PySpec signatures are `sigs`; or why they are refused: a function
that the text defines twice, or whose translation isn't an extern function with exactly one clause
tagged by `p`, which is a requires with the tag `tag`, not free. -/
def formsOf (p : Profile) (tag mname : String) (sigs : Array StrataPython.Specs.Signature)
    (m : Module Py.env Info) : Except String (List (String × Form)) := do
  let names := sigs.toList.filterMap fun | .functionDecl d => some d.name | _ => none
  if let some n := firstRepeated names then throw s!"the clause forms of '{tag}' define '{n}' twice"
  if names.isEmpty then throw s!"the clause forms of '{tag}' define no function"
  names.mapM fun n => do
    let some f := m.raw.funcs.find? (·.name == PySpec.qualified mname [n])
      | throw s!"PySpec gives no function for the clause form '{n}' of '{tag}'"
    unless f.extern do throw s!"the clause form '{n}' of '{tag}' is not an extern function"
    let tagged := (f.contract.requires.toList.map (true, ·) ++ f.contract.ensures.toList.map (false, ·)).filter
      fun (_, c) => (c.message.bind p.tagOf?).isSome
    match tagged with
    | [(true, c)] =>
      unless c.message.bind p.tagOf? == some tag && !c.free do
        throw s!"the tagged clause of the clause form '{n}' of '{tag}' is not a requires of '{tag}'"
      pure (n, { params := f.params, region := c.region })
    | _ => throw s!"PySpec doesn't translate the clause form '{n}' of '{tag}' to exactly one tagged requires"

/-- The first read function of `reads` that no form of `forms` defines, if any; `forms` gives the
forms of each `requires` property, by its tag. -/
def readWithoutForm (reads : List ReadFunction) (forms : List (String × List (String × Form))) :
    Option String :=
  let defined : Std.HashSet String := forms.foldl (fun s (_, fs) => fs.foldl (fun s (n, _) => s.insert n) s) {}
  (reads.find? (!defined.contains ·.function)).map (·.function)

/-! ## The checks -/

/-- A clause of a function, as the checks see it: whether it is a requires, and the clause. -/
abbrev TaggedClause := Bool × Clause Py.env Info

/-- The clauses of function `f` whose tag is `tag`, each with whether it is a requires. -/
def taggedClauses (p : Profile) (tag : String) (f : Func Py.env Info) : List TaggedClause :=
  (f.contract.requires.toList.map (true, ·) ++ f.contract.ensures.toList.map (false, ·)).filter
    fun (_, c) => c.message.bind p.tagOf? == some tag

/-- Why the clause `(isReq, c)` of function `f` of module `mm` can't back the property with tag
`tag`, if it can't, besides its region: it must be a requires, not free, of an extern function. -/
def clauseKindProblem (tag : String) (mm : ModelModule) (f : Func Py.env Info) : TaggedClause → Option String
  | (isReq, c) =>
    let at_ := s!"the clause of '{tag}' of {Build.nameText f.name} in the module '{mm.name}'"
    if !isReq then some s!"{at_} is an ensures, which a call assumes"
    else if c.free then some s!"{at_} is free"
    else if !f.extern then some s!"{at_} is on a defined function"
    else none

/-- The clause check of the `deny` property with tag `tag` on the modules `ms`. -/
def denyCheck (p : Profile) (tag : String) (ms : Array ModelModule) : ShapeCheck.Result := Id.run do
  for mm in ms do
    for f in mm.module.raw.funcs do
      for tc in taggedClauses p tag f do
        if let some why := clauseKindProblem tag mm f tc then return .failed mm.origin why
        unless isDenyRegion tc.2.region do
          return .failed mm.origin
            s!"the clause of '{tag}' of {Build.nameText f.name} in the module '{mm.name}' isn't assert False"
  return .passed

/-- The clause check of the `requires` property with tag `tag` and the forms `forms` on the modules
`ms`. -/
def requiresCheck (p : Profile) (tag : String) (forms : List (String × Form)) (ms : Array ModelModule) :
    ShapeCheck.Result := Id.run do
  for mm in ms do
    let byName : Std.HashMap Name Form :=
      forms.foldl (fun t (n, fm) => t.insert (PySpec.qualified mm.name [n]) fm) {}
    for f in mm.module.raw.funcs do
      let tcs := taggedClauses p tag f
      let fname := Build.nameText f.name
      match byName[f.name]? with
      | some fm =>
        if tcs.isEmpty then
          return .failed mm.origin s!"{fname} in the module '{mm.name}' has a clause form of '{tag}' but no clause of it"
        for tc in tcs do
          if let some why := clauseKindProblem tag mm f tc then return .failed mm.origin why
          unless RegionMatch.clauseMatch f.params fm.params tc.2.region fm.region do
            return .failed mm.origin
              s!"the clause of '{tag}' of {fname} in the module '{mm.name}' isn't its clause form"
      | none =>
        unless tcs.isEmpty do
          return .failed mm.origin s!"{fname} in the module '{mm.name}' has a clause of '{tag}' but no clause form"
  return .passed

/-- The clause checks of the profile `p`'s `deny` and `requires` properties on the modules `ms`,
one per property, in the profile's order; `forms` gives the forms of each `requires` property, by
its tag. A `requires` property without forms fails. -/
def shapeChecks (p : Profile) (forms : List (String × List (String × Form))) (ms : Array ModelModule) :
    Array ShapeCheck :=
  (p.properties.filterMap fun q => match q.shape with
    | .escape => none
    | .deny .. => some { tag := q.tag, result := denyCheck p q.tag ms }
    | .requires .. => some { tag := q.tag, result := match forms.find? (·.1 == q.tag) with
        | some (_, fs) => requiresCheck p q.tag fs ms
        | none => .failed .task s!"the property '{q.tag}' has no clause forms" }).toArray

/-- Why module `mm` can't reach the lowering because of a ghost, if it can't: it declares one, or a
constant of it names one. -/
def ghostProblem (mm : ModelModule) : Option String :=
  match mm.module.raw.ghostRefs[0]? with
  | some g => some s!"the module '{mm.name}' declares or names the ghost {Build.nameText g}"
  | none => none

end

end -- public section

end StrataPython.Dyn.Verify
