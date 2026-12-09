/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Rules.Ops
public import StrataDyn.Exec.Leaf

set_option autoImplicit false

/-!
# `+` and `+=` on the built-in classes

The operands are of exactly the classes `int`, `bool`, `str`, `tuple`, `NoneType`, `list` and
`dict`. Each is a concrete value, and each list or dict holds its class's payload. No operand is an
object of the run's model table. On such operands `a + b` and `a += b` end at the rule's first leaf
(`leaf`), without a gap, a fault or a request. The leaf is a concrete value of the class that
`addResult` or `iAddResult` gives, or the new `TypeError` whose message `Proto.addTypeErrorMessage`
gives. In the second case the world changes by that one allocation only.

Key theorems: `Rules.add_endsAs`, `Rules.iAdd_endsAs`, `EndsAs.typeError`; for two ints or bools and
for two `str`s, the exact value and the unchanged world: `Rules.add_int`, `Rules.iAdd_int`,
`Rules.add_str`, `Rules.iAdd_str`.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects Strata.Dyn.ContractSem

-- Not `@[expose]`, as for the predicates of `Modules/ModelImportsProps.lean`: a proof that
-- unfolds these definitions reads the module with `import all`.
public section

section
variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

/-- **`v` is a value of exactly the built-in class `c`** in the world `w`, for `c` one of `int`,
`bool`, `str`, `tuple`, `NoneType`, `list` and `dict`. An `int` is a number or a symbolic hash. A
list or a dict is an object of the store whose class is that built-in type, not a subclass. -/
def Value.OfClass (w : ε.W) (v : Value) (c : Builtin) : Prop :=
  match v with
  | .int _ | .symHash _ => c = .int
  | .bool _ => c = .bool
  | .str _ => c = .str
  | .tuple _ => c = .tuple
  | .none => c = .NoneType
  | .obj id => (c = .list ∨ c = .dict) ∧
      ∃ o : Obj σ, (HasPart.get w : ObjStore σ).get? id = some o ∧ o.cls = .builtin c
  | _ => False

/-- **`v` is no symbolic hash**, so an `int` operand is a concrete int. The rules stop with a gap on
arithmetic with a hash whose number depends on the hash seed (`symCheck`). -/
def Value.Concrete (v : Value) : Prop := ∀ h, v ≠ .symHash h

/-- **If `v` is a stored object of exactly the class `list`, its payload is a list.** The store
alone doesn't ensure it: an object of that class can hold another payload. The list allocator
(`Prim.allocList`) makes an object of the class `list` with a list payload. -/
def Value.ListLayout (w : ε.W) (v : Value) : Prop :=
  ∀ id (o : Obj σ), v = .obj id → (HasPart.get w : ObjStore σ).get? id = some o →
    o.cls = .builtin .list → ∃ xs n, o.payload = .list xs n

/-- **If `v` is a stored object of exactly the class `dict`, its payload is a dict.** The store
alone doesn't ensure it: an object of that class can hold another payload. The dict allocator
(`Prim.allocDict`) makes an object of the class `dict` with a dict payload. -/
def Value.DictLayout (w : ε.W) (v : Value) : Prop :=
  ∀ id (o : Obj σ), v = .obj id → (HasPart.get w : ObjStore σ).get? id = some o →
    o.cls = .builtin .dict → ∃ t, o.payload = .dict t

/-- **The run's model table registers the object `v`, of the exact built-in class `c`, as nothing**:
no class row is `v`'s id (`ModelTable.objKind?`). A look at an object's class or parts reads the
table and stops with a gap on an object that it registers (`Prim.classOf`, `Prim.objGetGated`). A
model start's class rows are the class objects that the maker returns (`classRows`,
`startClasses`), not lists or dicts. -/
def Value.Unregistered (w : ε.W) (v : Value) (c : Builtin) : Prop :=
  ∀ id, v = .obj id → (HasPart.get w : Modules σ).models.objKind? id (.builtin c) = Option.none

/-- An operand of one of the seven classes, with its layouts, is an immediate of its class or a
stored list or dict of its class's payload, which the run's model table doesn't register. -/
private theorem Value.shape {w : ε.W} {v : Value} {c : Builtin} (h : v.OfClass (σ := σ) w c)
    (hc : v.Concrete) (hl : v.ListLayout (σ := σ) w) (hd : v.DictLayout (σ := σ) w)
    (hu : v.Unregistered (σ := σ) w c) :
    (∃ i, v = .int i ∧ c = .int) ∨ (∃ b, v = .bool b ∧ c = .bool) ∨
      (∃ s, v = .str s ∧ c = .str) ∨ (∃ xs, v = .tuple xs ∧ c = .tuple) ∨
      (v = .none ∧ c = .NoneType) ∨
      (∃ id d sl xs n, v = .obj id ∧ c = .list ∧
        (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .list, d, sl, .list xs n⟩ ∧
        (HasPart.get w : Modules σ).models.objKind? id (.builtin .list) = Option.none) ∨
      (∃ id d sl t, v = .obj id ∧ c = .dict ∧
        (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .dict, d, sl, .dict t⟩ ∧
        (HasPart.get w : Modules σ).models.objKind? id (.builtin .dict) = Option.none) := by
  cases v <;> simp only [Value.OfClass] at h
  case int i => exact .inl ⟨i, rfl, h⟩
  case symHash src => exact absurd rfl (hc src)
  case bool b => exact .inr <| .inl ⟨b, rfl, h⟩
  case str s => exact .inr <| .inr <| .inl ⟨s, rfl, h⟩
  case tuple xs => exact .inr <| .inr <| .inr <| .inl ⟨xs, rfl, h⟩
  case none => exact .inr <| .inr <| .inr <| .inr <| .inl ⟨rfl, h⟩
  case obj id =>
    obtain ⟨hc', ⟨cls, d, sl, p⟩, hg, hcls⟩ := h
    cases hcls
    rcases hc' with rfl | rfl
    · obtain ⟨xs, n, hp⟩ := hl id _ rfl hg rfl
      cases hp
      exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨id, d, sl, xs, n, rfl, rfl, hg, hu id rfl⟩
    · obtain ⟨t, hp⟩ := hd id _ rfl hg rfl
      cases hp
      exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨id, d, sl, t, rfl, rfl, hg, hu id rfl⟩

/-- The name of the built-in class `b` in CPython's messages, as `classTpName` gives it. -/
def Proto.builtinMsgName (b : Builtin) : String :=
  if b.info.tpName.isEmpty then b.info.name else b.info.tpName

/-- **The message of the `TypeError` that `a + b`, or `a += b` (`inPlace`), raises** for operands of
exactly the classes `ca` and `cb` among `int`, `bool`, `str`, `tuple`, `NoneType`, `list` and
`dict`, at a pair that raises (`addResult` or `iAddResult` is `none`). It is meant for those pairs
only: for other classes the rules' message can differ. It is built from the pieces of the rules' own
texts, in three cases:
- a list extended in place by a value that isn't iterable (`inplaceOp`);
- a `str`, a `tuple` or a list on the left of a concatenation with a partner it can't take
  (`binaryTail`'s `sq_concat` message);
- otherwise an unsupported pair (`binaryTail`'s last message). -/
def Proto.addTypeErrorMessage (inPlace : Bool) (ca cb : Builtin) : String :=
  let a := builtinMsgName ca
  let b := builtinMsgName cb
  match inPlace, ca with
  | true, .list => s!"'{b}' object is not iterable"
  | _, .str | _, .tuple | _, .list => s!"can only concatenate {a} (not \"{b}\") to {a}"
  | _, _ =>
    let sym := if inPlace then inplaceSymbol .add else binSymbol .add
    s!"unsupported operand type(s) for {sym}: '{a}' and '{b}'"

/-- The class of the value that `a + b` gives for operands of exactly the classes `ca` and `cb`
among `int`, `bool`, `str`, `tuple`, `NoneType`, `list` and `dict`; `none` when it raises
`TypeError`. The table holds on those seven classes only: it is `none` at other pairs, such as two
`float`s, whose sum is a `float`. -/
def addResult : Builtin → Builtin → Option Builtin
  | .int, .int | .int, .bool | .bool, .int | .bool, .bool => some .int
  | .str, .str => some .str
  | .list, .list => some .list
  | .tuple, .tuple => some .tuple
  | _, _ => none

/-- The class of the value that `a += b` gives for operands of exactly the classes `ca` and `cb`
among the seven of `addResult`: `list` for a list and a list, a tuple, a `str` or a dict; otherwise
what `a + b` gives. Like `addResult`, it holds on those seven classes only. -/
def iAddResult : Builtin → Builtin → Option Builtin
  | .list, .list | .list, .tuple | .list, .str | .list, .dict => some .list
  | ca, cb => addResult ca cb

/-- **The new `TypeError` with the message `msg`**, raised in the world `w`. Its one argument is the
message and its context the exception being handled. Its traceback is the marker. Its cause and
other parts are the allocator's defaults (`Prim.allocExc`). -/
def typeErrorObj (w : ε.W) (msg : String) : ObjData :=
  ⟨.builtin .TypeError, none, #[],
    .exc { args := .tuple #[Value.ofString msg], context := (HasPart.get w : Handled).exc,
           traceback := .traceback, fields := #[] }⟩

/-- **How a rule's first leaf `r` ends, from the world `w` to `w'`**, for the result class `k`. For
`some c` it is a concrete value of the class `c`. For `none` it is the new `TypeError` with the
message `msg` (`typeErrorObj`), raised along `err` as the object at the size of `w`'s store, and
`w'` is `w` with that one object allocated. -/
def EndsAs (err : Target E [Value]) (w w' : ε.W) (r : Value ⊕ Stop E) (msg : String) :
    Option Builtin → Prop
  | some c => ∃ v, r = .inl v ∧ v.OfClass (σ := σ) w' c ∧ v.Concrete
  | none =>
    (∃ s, r = .inr s ∧
      (Sem.stop s : Sem ε E Value) = jump err (.obj (HasPart.get w : ObjStore σ).size)) ∧
    w' = HasPart.set w ((HasPart.get w : ObjStore σ).alloc (typeErrorObj w msg).lift).1

/-- **The kind of a `TypeError` ending**: in the after-world, the raised object has the class
`TypeError`. -/
theorem EndsAs.typeError [LawfulHasPart ε.W (ObjStore σ)] {err : Target E [Value]} {w w' : ε.W}
    {r : Value ⊕ Stop E} {msg : String} (h : EndsAs (σ := σ) err w w' r msg none) :
    ∃ s id, r = .inr s ∧ (Sem.stop s : Sem ε E Value) = jump err (.obj id) ∧
      ((HasPart.get w' : ObjStore σ).get? id).map (·.cls) = some (.builtin .TypeError) := by
  obtain ⟨⟨s, hr, hs⟩, rfl⟩ := h
  refine ⟨s, _, hr, hs, ?_⟩
  simp only [LawfulHasPart.get_set, ObjStore.alloc, ObjStore.get?, ObjStore.size,
    Array.getElem?_push_size, Option.map_some, ObjG.lift, typeErrorObj]

/-- Follow a rule's tree through its world updates to its first leaf. Each read of the store is
rewritten with the facts `hs`, and the list write's range check is decided. -/
local syntax "leaf_steps" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
local macro_rules
  | `(tactic| leaf_steps [$hs,*]) => `(tactic|
      (repeat (first
          | (refine (leaf_update _ _).trans ?_
             try simp only [Sem.bindAfter, Sem.bind, Prim.objData?, ModelTable.objIn?, $hs,*])
          | simp only [Option.bind_some, Option.map_some, PayloadG.data?, Prim.listOf,
              Prim.ListChange.splice, Nat.le_refl, decide_true, Bool.and_self, Bool.not_true,
              Bool.false_eq_true, ite_false, $hs,*])
       exact rfl))

/-- Show that a rule's first leaf ends as `EndsAs` says. It is a value of the result class, or the
new `TypeError` with the world that allocates it. -/
local syntax "ends_close" : tactic
local macro_rules
  | `(tactic| ends_close) => `(tactic|
      (simp only [addResult, iAddResult, EndsAs, LawfulHasPart.modifyGet_eq]
       first
         | (refine ⟨_, rfl, rfl, ?_⟩; intro _ h; cases h)
         | exact ⟨⟨_, rfl, rfl⟩, rfl⟩
         | (refine ⟨_, rfl, ⟨Or.inl rfl, ?_⟩, ?_⟩
            · simp [LawfulHasPart.get_set, ObjStore.get?_alloc, ObjStore.get?_update_self,
                ObjG.lift, *]
            · intro _ h; cases h)))

/-- Follow a rule's tree to its first leaf (`leaf_steps`) and show how it ends (`ends_close`). -/
local syntax "leaf_ends_as" "[" Lean.Parser.Tactic.simpArg,* "]" : tactic
local macro_rules
  | `(tactic| leaf_ends_as [$hs,*]) => `(tactic|
      (refine ⟨?r, ?w', ?h, ?e⟩
       case h => leaf_steps [$hs,*]
       case e => ends_close))

/-- **The ending of `rule a b` for the operand `a` of the class `ca`**, from the world `w`. It
covers every operand `b` of the seven classes with its layouts, which the run's model table doesn't
register. The ending is as `EndsAs` says, for the result class `res ca cb` and the message of the
`TypeError` (`inPlace`). -/
def Row (rule : Value → Value → Target E [Value] → Sem ε E Value) (inPlace : Bool)
    (res : Builtin → Builtin → Option Builtin) (w : ε.W) (a : Value) (ca : Builtin) : Prop :=
  ∀ (b : Value) (cb : Builtin) (err : Target E [Value]), b.OfClass (σ := σ) w cb → b.Concrete →
    b.ListLayout (σ := σ) w → b.DictLayout (σ := σ) w → b.Unregistered (σ := σ) w cb →
    ∃ r w', leaf (rule a b err) w = some (r, w') ∧
      EndsAs err w w' r (Proto.addTypeErrorMessage inPlace ca cb) (res ca cb)

/-- Prove a `Row`: the shape of the second operand, then each case's walk to its ending. -/
local syntax "row_ends" : tactic
local macro_rules
  | `(tactic| row_ends) => `(tactic|
      (intro b cb err hb hcb hlb hdb hub
       rcases Value.shape hb hcb hlb hdb hub with
         ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
           ⟨_, _, _, _, _, rfl, rfl, _, _⟩ | ⟨_, _, _, _, rfl, rfl, _, _⟩ <;>
       clear hb hcb hlb hdb hub <;>
       subst_vars <;>
       leaf_ends_as [*]))

set_option maxRecDepth 20000 in
/-- **`a + b` for `a` the `int` `i`.** For each `b` of the seven classes under `Row`'s premises, the
first leaf is a concrete value of the class `addResult .int cb`, or the new `TypeError`. -/
private theorem add_row_int [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (i : Int) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.int i) .int := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a + b` for `a` the `bool` `x`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `addResult .bool cb`, or the new `TypeError`. -/
private theorem add_row_bool [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (x : Bool) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.bool x) .bool := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a + b` for `a` the `str` `x`.** For each `b` of the seven classes under `Row`'s premises, the
first leaf is a concrete value of the class `addResult .str cb`, or the new `TypeError`. -/
private theorem add_row_str [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (x : PyStr) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.str x) .str := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a + b` for `a` the tuple `xs`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `addResult .tuple cb`, or the new `TypeError`. -/
private theorem add_row_tuple [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (xs : Array Value) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.tuple xs) .tuple := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a + b` for `a` `None`.** For each `b` of the seven classes under `Row`'s premises, the first
leaf is a concrete value of the class `addResult .NoneType cb`, or the new `TypeError`. -/
private theorem add_row_none [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) :
    Row (σ := σ) (E := E) Rules.add false addResult w .none .NoneType := by
  row_ends

/-- **`a + b` for `a` the stored list `id`, which the model table doesn't register.** For each `b`
of the seven classes under `Row`'s premises, the first leaf is a concrete value of the class
`addResult .list cb`, or the new `TypeError`. -/
private theorem add_row_list [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W)
    {id : ObjId} {d : Option ObjId} {sl xs : Array Value} {n : Nat}
    (hg : (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .list, d, sl, .list xs n⟩)
    (hu : (HasPart.get w : Modules σ).models.objKind? id (.builtin .list) = none) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.obj id) .list := by
  row_ends

/-- **`a + b` for `a` the stored dict `id`, which the model table doesn't register.** For each `b`
of the seven classes under `Row`'s premises, the first leaf is a concrete value of the class
`addResult .dict cb`, or the new `TypeError`. -/
private theorem add_row_dict [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W)
    {id : ObjId} {d : Option ObjId} {sl : Array Value} {t : DictTable}
    (hg : (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .dict, d, sl, .dict t⟩)
    (hu : (HasPart.get w : Modules σ).models.objKind? id (.builtin .dict) = none) :
    Row (σ := σ) (E := E) Rules.add false addResult w (.obj id) .dict := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a += b` for `a` the `int` `i`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `iAddResult .int cb`, or the new `TypeError`. -/
private theorem iAdd_row_int [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (i : Int) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.int i) .int := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a += b` for `a` the `bool` `x`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `iAddResult .bool cb`, or the new `TypeError`. -/
private theorem iAdd_row_bool [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (x : Bool) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.bool x) .bool := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a += b` for `a` the `str` `x`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `iAddResult .str cb`, or the new `TypeError`. -/
private theorem iAdd_row_str [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (x : PyStr) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.str x) .str := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a += b` for `a` the tuple `xs`.** For each `b` of the seven classes under `Row`'s premises,
the first leaf is a concrete value of the class `iAddResult .tuple cb`, or the new `TypeError`. -/
private theorem iAdd_row_tuple [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (xs : Array Value) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.tuple xs) .tuple := by
  row_ends

set_option maxRecDepth 20000 in
/-- **`a += b` for `a` `None`.** For each `b` of the seven classes under `Row`'s premises, the first
leaf is a concrete value of the class `iAddResult .NoneType cb`, or the new `TypeError`. -/
private theorem iAdd_row_none [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w .none .NoneType := by
  row_ends

/-- **`a += b` for `a` the stored list `id`, which the model table doesn't register.** For each `b`
of the seven classes under `Row`'s premises, the first leaf is a concrete value of the class
`iAddResult .list cb`, or the new `TypeError`. -/
private theorem iAdd_row_list [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W)
    {id : ObjId} {d : Option ObjId} {sl xs : Array Value} {n : Nat}
    (hg : (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .list, d, sl, .list xs n⟩)
    (hu : (HasPart.get w : Modules σ).models.objKind? id (.builtin .list) = none) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.obj id) .list := by
  row_ends

set_option maxHeartbeats 400000 in
/-- **`a += b` for `a` the stored dict `id`, which the model table doesn't register.** For each `b`
of the seven classes under `Row`'s premises, the first leaf is a concrete value of the class
`iAddResult .dict cb`, or the new `TypeError`. -/
private theorem iAdd_row_dict [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W)
    {id : ObjId} {d : Option ObjId} {sl : Array Value} {t : DictTable}
    (hg : (HasPart.get w : ObjStore σ).get? id = some ⟨.builtin .dict, d, sl, .dict t⟩)
    (hu : (HasPart.get w : Modules σ).models.objKind? id (.builtin .dict) = none) :
    Row (σ := σ) (E := E) Rules.iAdd true iAddResult w (.obj id) .dict := by
  row_ends

/-- **`a + b` ends on the seven classes.** Its operands are of exactly the classes `ca` and `cb`
among `int`, `bool`, `str`, `tuple`, `NoneType`, `list` and `dict`. Neither is a symbolic hash, each
list or dict holds its class's payload, and neither is an object of the run's model table. Then the
rule's first leaf is one of two endings. It is a concrete value of the class `addResult ca cb`, or
the new `TypeError` with the message `Proto.addTypeErrorMessage false ca cb`, where the world
changes by that one allocation only. Of a value it gives the class and that it is concrete, not
which object it is or what it holds. It is a leaf of the rule's tree, so the rule makes no request
before it: a fact about the tree, not about the machine's steps. -/
theorem Rules.add_endsAs [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (a b : Value) (ca cb : Builtin)
    (err : Target E [Value])
    (ha : a.OfClass (σ := σ) w ca) (hb : b.OfClass (σ := σ) w cb)
    (hca : a.Concrete) (hcb : b.Concrete)
    (hla : a.ListLayout (σ := σ) w) (hlb : b.ListLayout (σ := σ) w)
    (hda : a.DictLayout (σ := σ) w) (hdb : b.DictLayout (σ := σ) w)
    (hua : a.Unregistered (σ := σ) w ca) (hub : b.Unregistered (σ := σ) w cb) :
    ∃ r w', leaf (Rules.add (σ := σ) a b err) w = some (r, w') ∧
      EndsAs err w w' r (Proto.addTypeErrorMessage false ca cb) (addResult ca cb) := by
  rcases Value.shape ha hca hla hda hua with
    ⟨i, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨xs, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨id, d, sl, xs, n, rfl, rfl, hg, hu⟩ | ⟨id, d, sl, t, rfl, rfl, hg, hu⟩
  · exact add_row_int w i b cb err hb hcb hlb hdb hub
  · exact add_row_bool w x b cb err hb hcb hlb hdb hub
  · exact add_row_str w x b cb err hb hcb hlb hdb hub
  · exact add_row_tuple w xs b cb err hb hcb hlb hdb hub
  · exact add_row_none w b cb err hb hcb hlb hdb hub
  · exact add_row_list w hg hu b cb err hb hcb hlb hdb hub
  · exact add_row_dict w hg hu b cb err hb hcb hlb hdb hub

/-- **`a += b` ends on the seven classes.** Its operands are of exactly the classes `ca` and `cb`
among `int`, `bool`, `str`, `tuple`, `NoneType`, `list` and `dict`. Neither is a symbolic hash, each
list or dict holds its class's payload, and neither is an object of the run's model table. Then the
rule's first leaf is one of two endings. It is a concrete value of the class `iAddResult ca cb`, or
the new `TypeError` with the message `Proto.addTypeErrorMessage true ca cb`, where the world
changes by that one allocation only. Of a value it gives the class and that it is concrete, not
which object it is or what it holds. It is a leaf of the rule's tree, so the rule makes no request
before it: a fact about the tree, not about the machine's steps. -/
theorem Rules.iAdd_endsAs [LawfulHasPart ε.W (ObjStore σ)] (w : ε.W) (a b : Value) (ca cb : Builtin)
    (err : Target E [Value])
    (ha : a.OfClass (σ := σ) w ca) (hb : b.OfClass (σ := σ) w cb)
    (hca : a.Concrete) (hcb : b.Concrete)
    (hla : a.ListLayout (σ := σ) w) (hlb : b.ListLayout (σ := σ) w)
    (hda : a.DictLayout (σ := σ) w) (hdb : b.DictLayout (σ := σ) w)
    (hua : a.Unregistered (σ := σ) w ca) (hub : b.Unregistered (σ := σ) w cb) :
    ∃ r w', leaf (Rules.iAdd (σ := σ) a b err) w = some (r, w') ∧
      EndsAs err w w' r (Proto.addTypeErrorMessage true ca cb) (iAddResult ca cb) := by
  rcases Value.shape ha hca hla hda hua with
    ⟨i, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨xs, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨id, d, sl, xs, n, rfl, rfl, hg, hu⟩ | ⟨id, d, sl, t, rfl, rfl, hg, hu⟩
  · exact iAdd_row_int w i b cb err hb hcb hlb hdb hub
  · exact iAdd_row_bool w x b cb err hb hcb hlb hdb hub
  · exact iAdd_row_str w x b cb err hb hcb hlb hdb hub
  · exact iAdd_row_tuple w xs b cb err hb hcb hlb hdb hub
  · exact iAdd_row_none w b cb err hb hcb hlb hdb hub
  · exact iAdd_row_list w hg hu b cb err hb hcb hlb hdb hub
  · exact iAdd_row_dict w hg hu b cb err hb hcb hlb hdb hub

/-- **The int of an `int` or a `bool`** in the numbers' arithmetic, as the rules read it
(`Value.toNum?`, then `Arith.Num.toInt?`): `True` is 1 and `False` is 0; `none` for any other value.
-/
def Value.intOf? (v : Value) : Option Int := v.toNum?.bind Arith.Num.toInt?

/-- An operand with an int is an `int` of that int, or a `bool` whose int it is. -/
private theorem Value.intOf?_some {v : Value} {i : Int} (h : v.intOf? = some i) :
    v = .int i ∨ ∃ x, v = .bool x ∧ (if x then 1 else 0) = i := by
  cases v <;> simp only [Value.intOf?, Value.toNum?, Option.bind_none, Option.bind_some,
    Arith.Num.toInt?, Option.some.injEq, reduceCtorEq] at h
  case int => exact .inl (congrArg _ h)
  case bool x => exact .inr ⟨x, rfl, h⟩

/-- **`a + b` of two ints or bools** is the int of the sum of their ints (`Value.intOf?`), and the
world is as it was. -/
theorem Rules.add_int (w : ε.W) {a b : Value} {i j : Int} (err : Target E [Value])
    (ha : a.intOf? = some i) (hb : b.intOf? = some j) :
    leaf (Rules.add (σ := σ) a b err) w = some (.inl (.int (i + j)), w) := by
  rcases Value.intOf?_some ha with rfl | ⟨x, rfl, rfl⟩ <;>
    rcases Value.intOf?_some hb with rfl | ⟨y, rfl, rfl⟩ <;> exact rfl

/-- **`s + t` of two `str`s** is the `str` of the concatenation of their texts (`PyStr.append`), and
the world is as it was. -/
theorem Rules.add_str (w : ε.W) (s t : PyStr) (err : Target E [Value]) :
    leaf (Rules.add (σ := σ) (.str s) (.str t) err) w = some (.inl (.str (s.append t)), w) := by
  leaf_steps []

/-- **`a += b` of two ints or bools** is the int of the sum of their ints (`Value.intOf?`), and the
world is as it was. -/
theorem Rules.iAdd_int (w : ε.W) {a b : Value} {i j : Int} (err : Target E [Value])
    (ha : a.intOf? = some i) (hb : b.intOf? = some j) :
    leaf (Rules.iAdd (σ := σ) a b err) w = some (.inl (.int (i + j)), w) := by
  rcases Value.intOf?_some ha with rfl | ⟨x, rfl, rfl⟩ <;>
    rcases Value.intOf?_some hb with rfl | ⟨y, rfl, rfl⟩ <;> exact rfl

set_option maxRecDepth 20000 in
/-- **`s += t` of two `str`s** is the `str` of the concatenation of their texts (`PyStr.append`),
and the world is as it was. -/
theorem Rules.iAdd_str (w : ε.W) (s t : PyStr) (err : Target E [Value]) :
    leaf (Rules.iAdd (σ := σ) (.str s) (.str t) err) w = some (.inl (.str (s.append t)), w) := by
  leaf_steps []

end

end

end StrataPython.Dyn.Sem
