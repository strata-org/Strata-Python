/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.TableCert
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Sem.TableCert
meta import Lean.Compiler.IR

set_option autoImplicit false

/-!
# The direct path of a dict lookup

`Prim.dictLocateFromFast` takes the direct path for a probe of class `builtin` in a table that holds
no key of class `symHash` or `user` (`DictTable.directPath`), and its `@[csimp]` lemma proves it
equal to `Prim.dictLocateFrom`.  These tests pin:

* when the guard holds: for a dict of `str` keys and of `int` keys, again after a `user` key is
  added and deleted, and not with a `user` key, with a key of class `symHash`, or for a probe of
  class `user`;
* the three branches of the pure comparison, with their gaps;
* the reads of the store, counted on the tree that the lookup gives in a world: the direct path
  makes exactly the reads of the general path, `Prim.dictLocateFrom`'s body, with the same answer;
* that the compiled `Prim.dictFind`, `Prim.dictFindIn`, `Prim.dictFindAt`, `Prim.dictSetWith` and
  `Prim.dictDeleteWith` run the fast constant, and not `Prim.dictLocateFrom`'s own code;
* that the compiled dict primitives read the table as `Prim.dictOfFast` does, with no copy of the
  object, and not through `Prim.dictOf`'s or `Prim.dictOrOwner`'s own code;
* that the three `@[csimp]` lemmas of the dict primitives use only Lean's standard axioms.
-/

namespace StrataPython.Dyn.Sem.DictLookupFastTest

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects StrataPython.Dyn.Sem

/-- Two results are equal when both are results, or both errors, with equal contents. -/
local instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok x, .ok y => x == y
    | .error x, .error y => x == y
    | _, _ => false

/-- A dict of the entries `es`: hash, key, class. -/
def table (es : List (Hash × Value × KeyClass)) : DictTable :=
  es.foldl (fun t (h, k, c) => t.insertNew ⟨h, k, c⟩ (.int 0)) .empty

/-- The hash that the lookup computes for an immediate key. -/
def hashOf (v : Value) : Hash :=
  match v.immHash with
  | .hash h => h
  | _ => .exact 0

def a : Value := .ofString "a"
def b : Value := .ofString "b"
def strs : DictTable := table [(hashOf a, a, .builtin), (hashOf b, b, .builtin)]

def big : Value := .int (2 ^ 61)
/-- `{1: 0, 2**61: 0, 3: 0}` after `del d[3]`: `1` and `2**61` have the same hash. -/
def ints : DictTable :=
  (table [(hashOf (.int 1), .int 1, .builtin), (hashOf big, big, .builtin),
    (hashOf (.int 3), .int 3, .builtin)]).deleteAt 2
#guard hashOf (.int 1) == hashOf big && ints.deleted

def userKey : Hash × Value × KeyClass := (.symbolic (.addr 7), .obj 7, .user)
def sh : Value := .symHash (.buffer [99].toByteArray)
def symKey : Hash × Value × KeyClass := (hashOf sh, sh, .symHash)

/-! ## The guard -/

#guard strs.directPath .builtin && ints.directPath .builtin
#guard !(table [(hashOf a, a, .builtin), userKey]).directPath .builtin
#guard !(table [(hashOf a, a, .builtin), symKey]).directPath .builtin
-- A table that held a user key takes the direct path again once the key is deleted.
#guard ((table [(hashOf a, a, .builtin), userKey]).deleteAt 1).directPath .builtin
-- A probe whose comparison may run user code never takes it.
#guard !strs.directPath .user
-- The guard gives `plainKeys`, the dataclasses' check of a namespace.
#guard strs.plainKeys && ints.plainKeys &&
  ((table [(hashOf a, a, .builtin), userKey]).deleteAt 1).plainKeys

/-! ## The comparison -/

-- Two objects: by identity, and a gap for two different ones.
#guard lookupComparePure (.obj 5) (.obj 5) == .ok true
#guard lookupComparePure (.obj 5) (.obj 6) == .error "comparing two objects is not modelled yet"
-- Two symbolic hash values: by their sources, and a gap for different ones.
#guard lookupComparePure sh sh == .ok true
#guard lookupComparePure sh (.symHash (.buffer [98].toByteArray)) ==
  .error "== on two possibly equal symbolic hash values depends on the hash seed"
-- Any other pair by `pyEqImm`: `0.0 == -0.0`, `1 == 1.0`, a NaN is not decided, and an object
-- against an immediate is not decided either.
#guard lookupComparePure (.float 0) (.float 0x8000000000000000) == .ok true
#guard lookupComparePure (.int 1) (.float 0x3FF0000000000000) == .ok true
#guard lookupComparePure (.int 1) big == .ok false
#guard lookupComparePure a b == .ok false
#guard lookupComparePure (.float 0x7FF8000000000000) (.float 0x7FF8000000000000) ==
  .error "comparing these dict keys is not modelled yet"
#guard lookupComparePure (.obj 5) (.int 5) == .error "comparing these dict keys is not modelled yet"

/-! ## The reads of the store

A lookup is run on its tree in a world whose object 0 is the dict.  Each read of the store is one
update of the world, so the count is: one read of the table before the probe's class, one more for
a probe that is an object (its class), then the keys' version before the loop, and one after each
compared entry. -/

local instance : Decode Run := ⟨PySem.interp Run⟩

/-- The tree of `m` at the engine boundary, with no regions, ending in its result or its
exception. -/
def treeOfPy {e : Level} {fr : Bool} {α : Type} (m : PyM Run e fr α) :
    BTree Run [] [] Unit (Except Value α) :=
  treeOf m.1 [] [] Unit (pyTags Run) #[] ⟨0⟩ (fun x => .ret (.ok x)) (fun v => .ret (.error v))

/-- Run the tree `t` from the world `w`, for at most `fuel` nodes: the number of updates of the
world on the way, and the result, or the message of the gap that ends the run. -/
def walk {R : Type} : Nat → BTree Run [] [] Unit R → World Run → Nat × Except String R
  | 0, _, _ => (0, .error "out of fuel")
  | _ + 1, .ret x, _ => (0, .ok x)
  | _ + 1, .stop (.fault (.gap msg)), _ => (0, .error msg)
  | _ + 1, .stop _, _ => (0, .error "another stop")
  | n + 1, .choose k, w => walk n (k 0) w
  | _ + 1, .vis _ _, _ => (0, .error "a request to the machine")
  | n + 1, .update f, w =>
    let (w', t') := f w
    let (c, r) := walk n t' w'
    (c + 1, r)

/-- A world whose object 0 is a dict with the table `t`, and whose objects 1 and 2 are instances
of `object`. -/
def worldOf (t : DictTable) : World Run :=
  { store := { objs := #[{ cls := .builtin .dict, payload := .dict t },
    { cls := .builtin .object, payload := .plain },
    { cls := .builtin .object, payload := .plain }] } }

/-- The read of the dict's table. -/
def read : PyM Run .reads true DictTable := Prim.dictOf 0

/-- The comparison of a key whose `==` may run user code: never called here. -/
def eqNever (_ : Value) : PyM Run .reads true Bool := PyM.gap "eq"

/-- A copy of `Prim.dictLocate`'s body, the general lookup, which compiled code runs only off the
direct path. -/
def generalLocate (k : Value) (h? : Option Hash) :
    PyM Run .reads true (Option Nat × KeyClass × Hash) := do
  let t ← read
  let (kc, h) ← (Prim.probeOf k h?).relax.lift Level.AtLeast.le
  let ops : LookupOps (PyM Run .reads true) :=
    ⟨PyM.gap, none, eqNever, (·.keysVersion) <$> read, fun _ _ => pure false⟩
  pure (← dictLookup ops t k kc h, kc, h)

/-- The fast lookup, with the same arguments. -/
def fastLocate (k : Value) (h? : Option Hash) :
    PyM Run .reads true (Option Nat × KeyClass × Hash) :=
  do Prim.dictLocateFromFast (← read) read none k h? eqNever

/-- The reads of a lookup of `k` in the dict `t`, and its answer: the position found, or the
gap. -/
def runLocate (m : Value → Option Hash → PyM Run .reads true (Option Nat × KeyClass × Hash))
    (t : DictTable) (k : Value) (h? : Option Hash := none) : Nat × Except String (Option Nat) :=
  let (n, r) := walk 1000 (treeOfPy (m k h?)) (worldOf t)
  (n, match r with
    | .ok (.ok (i, _, _)) => .ok i
    | .ok (.error _) => .error "raised"
    | .error msg => .error msg)

/-- The fast lookup's reads and answer, when they are the general lookup's. -/
def fastAsGeneral (t : DictTable) (k : Value) (h? : Option Hash := none) :
    Option (Nat × Except String (Option Nat)) :=
  let r := runLocate fastLocate t k h?
  if r == runLocate generalLocate t k h? then some r else none

-- An absent key: the table, then the keys' version once.
#guard fastAsGeneral ints (.int 5) == some (2, .ok none)
-- Found at the first candidate: one more read after the comparison.
#guard fastAsGeneral ints (.int 1) == some (3, .ok (some 0))
-- Found at the second candidate, after a deletion: one more again.
#guard fastAsGeneral ints big == some (4, .ok (some 1))
#guard fastAsGeneral strs b == some (3, .ok (some 1))
-- Two different objects of built-in classes: the table, the probe's class, and the keys' version
-- once, then the comparison's gap; the same object is found by identity.
def objs : DictTable := table [(.exact 7, .obj 1, .builtin)]
#guard objs.directPath .builtin
#guard fastAsGeneral objs (.obj 2) (some (.exact 7)) ==
  some (3, .error "comparing two objects is not modelled yet")
#guard fastAsGeneral objs (.obj 1) (some (.exact 7)) == some (4, .ok (some 0))
-- Off the direct path, the fast lookup is the general one: here a choice is needed, at a level
-- without one, so the lookup stops after the table's read.
#guard fastAsGeneral (table [(hashOf a, a, .builtin), userKey]) b ==
  some (1, .error "a dict lookup where hashes may collide, at a level without choices")

-- `Prim.dictFind`, as compiled, makes the same reads, and one more for the value it finds.
/-- The reads of `dictFind` of `k` in the dict `t`, and the value it finds, rendered. -/
def runFind (t : DictTable) (k : Value) : Nat × Except String (Option String) :=
  let (n, r) := walk 1000 (treeOfPy (Prim.dictFind (e := .reads) (fr := true) (.obj 0) k none
    eqNever)) (worldOf t)
  (n, match r with
    | .ok (.ok v) => .ok (v.map reprStr)
    | .ok (.error _) => .error "raised"
    | .error msg => .error msg)
#guard runFind ints (.int 5) == (2, .ok none)
#guard runFind ints (.int 1) == (4, .ok (some (reprStr (Value.int 0))))
#guard runFind ints big == (5, .ok (some (reprStr (Value.int 0))))

/-! ## The compiled callers run the fast constant -/

open Lean in
/-- The names that the compiled code of `f` calls, with the code that the compiler made from `f`
followed: the declarations named `f.…` (`f._redArg`, `f._elam_0`, `f._boxed`) and the copies of
other definitions specialized at them (`g._at_.f.…`).  With `lifted`, the lambdas that the compiler
lifted out of any definition (`g._elam_0`, `g._lam_1`) are followed too: the compiler shares one
such lambda between the definitions whose code holds it.  It gives `none` when the walk runs out of
`fuel` before it has visited every declaration that it should follow, so that a walk cut short
fails the checks below instead of passing them. -/
meta def calledBy (env : Environment) (f : Name) (fuel : Nat := 2000) (lifted : Bool := false) :
    Option (Array Name) := Id.run do
  let fc := f.components
  let isLifted (c : Name) : Bool := c.components.any fun
    | .str _ s => s.startsWith "_elam_" || s.startsWith "_lam_"
    | _ => false
  let made (c : Name) : Bool :=
    f.isPrefixOf c || (lifted && isLifted c) ||
      let cs := c.components
      (List.range cs.length).any fun i => cs[i]? == some `_at_ && fc.isPrefixOf (cs.drop (i + 1))
  let mut todo : Array Name := #[f]
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  for _ in [0:fuel] do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := IR.findEnvDecl env n | continue
    for c in IR.collectUsedDecls env [d] do
      out := out.push c
      if made c then todo := todo.push c
  return if todo.any (!seen.contains ·) then none else some out

open Lean in
/-- Whether the compiled code of `f` calls `Prim.dictLocateFromFast` or a copy of it, and neither
`Prim.dictLocateFrom` nor its `_redArg` code nor a copy of it.  Lambdas that the compiler lifted out
of `Prim.dictLocateFrom` (`Prim.dictLocateFrom._elam_0`) may be shared with the fast constant.  The
walk follows the lifted lambdas: the compiled `Prim.dictDeleteWith` reaches the fast constant only
through a lambda that it shares with `Prim.dictSetWith`. -/
meta def runsFast (env : Environment) (f : Name) : Bool :=
  match calledBy env f (lifted := true) with
  | none => false
  | some cs =>
    let slow := ``Prim.dictLocateFrom
    cs.any (``Prim.dictLocateFromFast).isPrefixOf &&
      !cs.any fun c => c == slow || c == slow.str "_redArg" || (slow.str "_at_").isPrefixOf c

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [``Prim.dictFind, ``Prim.dictFindIn, ``Prim.dictFindAt, ``Prim.dictSetWith,
    ``Prim.dictDeleteWith].map (runsFast env)

-- The check answers `false` for code that doesn't call the fast constant: a primitive that does no
-- lookup, and this file's copy of the general lookup.
/-- info: [false, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [``Prim.dictPopitemWith, ``generalLocate].map (runsFast env)

-- A walk that runs out of fuel gives `none`, and the full walk of `Prim.dictFind` doesn't.
/-- info: [true, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [(calledBy env ``Prim.dictFind 10 (lifted := true)).isNone,
    (calledBy env ``Prim.dictFind (lifted := true)).isNone]

/-! ## The compiled dict primitives read the table with one node and no copy -/

/-- A copy of `Prim.dictOf`'s body, which reads the table through `Prim.objGet`'s copy of the
object. -/
def objGetDictOf (id : ObjId) : PyM Run .reads true DictTable := do
  match ← Prim.objGet id with
  | some { payload := .dict t, .. } => pure t
  | _ => PyM.failure s!"object {id} is not a dict"

open Lean in
/-- Whether the compiled code of `f` reads a dict's table as `Prim.dictOfFast` does: it never builds
`Prim.objGet`'s copy of the object (`PayloadG.data?`), and calls none of the own code of
`Prim.objGet`, `Prim.dictOf` and `Prim.dictOrOwner`. It must also call `ObjStore.get?` or a
specialization of it, but that doesn't single out the table's read: Lean reuses one specialization
of `ObjStore.get?` for every read of an object, named after the first definition that made it
(`Prim.objClass`), so the read of a key's class calls the same one. `Prim.dictOfFast` and
`Prim.dictOrOwnerFast` are `@[inline]`, so their code is part of `f`'s code, or of a lambda that `f`
shares with another definition, and not a call of its own. -/
meta def readsTableFast (env : Environment) (f : Name) : Bool :=
  match calledBy env f (lifted := true) with
  | none => false
  | some cs =>
    -- Exact names: `Prim.objGet._redArg._lam_1`, a read of the store, is shared by every primitive.
    let objGet := ``Prim.objGet
    cs.any (``ObjStore.get?).isPrefixOf && !cs.any (``PayloadG.data?).isPrefixOf &&
      !cs.any (fun c => c == objGet || c == objGet.str "_redArg") &&
      !cs.any (``Prim.dictOf).isPrefixOf && !cs.any (``Prim.dictOrOwner).isPrefixOf

/-- info: [true, true, true, true, true, true, true] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [``Prim.dictFind, ``Prim.dictFindAt, ``Prim.dictSet, ``Prim.dictDelete, ``Prim.dictPopitem, ``Prim.dictClear,
    ``Prim.dictTable].map (readsTableFast env)

-- The check answers `false` for the read through `Prim.objGet`, here and in the own code of
-- `Prim.dictOf` and `Prim.dictOrOwner`, compiled before their `@[csimp]` lemmas.
/-- info: [false, false, false] -/
#guard_msgs in
#eval show Lean.CoreM (List Bool) from do
  let env ← Lean.getEnv
  return [``objGetDictOf, ``Prim.dictOf, ``Prim.dictOrOwner].map (readsTableFast env)

/-! ## The `@[csimp]` lemmas use only the standard axioms

A `@[csimp]` lemma is trusted by the compiler, which accepts one proved with an axiom or `sorry`. -/

/--
info: 'StrataPython.Dyn.Sem.Prim.dictLocateFrom_eq_dictLocateFromFast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Prim.dictLocateFrom_eq_dictLocateFromFast

/--
info: 'StrataPython.Dyn.Sem.Prim.dictOf_eq_dictOfFast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Prim.dictOf_eq_dictOfFast

/--
info: 'StrataPython.Dyn.Sem.Prim.dictOrOwner_eq_dictOrOwnerFast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Prim.dictOrOwner_eq_dictOrOwnerFast

end StrataPython.Dyn.Sem.DictLookupFastTest
