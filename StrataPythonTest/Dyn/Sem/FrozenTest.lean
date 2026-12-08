/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Concrete

set_option autoImplicit false

/-!
# No rule changes an object's class, a tuple's items or a function's code and captures

* `Frozen` refuses a change of an existing object's class, of a tuple's items, of a function's
  code (with its defaults) and of a function's captures' objects, and allows a new object and a
  change of anything else.
* `stateSet` writes through `Prim.stateWrite`, which writes a state over a payload of its own kind
  and leaves any other payload as it is, so the write keeps a tuple's items whatever the world it
  runs on.  A constant write, which would erase a tuple, keeps no tuple, so no payload writer takes
  it.
* Unfolding each primitive that proves `Frozen` gives its code: the proofs it carries add no
  computation.  Python's effects take `same`, `immEq` and `inCall` from `Same`, `ImmEq` and the
  bracket's marker.
-/

namespace StrataPython.Dyn.Sem.FrozenTest

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects StrataPython.Dyn.Sem

variable {σ : Type} [Store σ] [Decode σ]

/-! ## `Frozen` -/

/-- A world whose only object is a tuple of `xs`. -/
def oneTuple (xs : Array Value) : World σ :=
  { store := ⟨#[⟨.builtin .tuple, none, #[], .tuple xs⟩]⟩ }

-- A change of the object's class, or of its items, is refused.
example (xs : Array Value) :
    ¬ Frozen (oneTuple (σ := σ) xs) ((oneTuple xs).updObj 0 fun o => { o with cls := .none }) :=
  fun h => by
    obtain ⟨_, ho, hc, -⟩ := h 0 _ rfl
    cases Option.some.inj ho.symm
    cases hc
example (xs : Array Value) :
    ¬ Frozen (oneTuple (σ := σ) xs)
      ((oneTuple xs).updObj 0 fun o => { o with payload := .plain }) :=
  fun h => by
    obtain ⟨_, ho, -, ht, -⟩ := h 0 _ rfl
    cases Option.some.inj ho.symm
    cases ht xs rfl
-- A change of its slots, a new object and a read are allowed.
example (xs : Array Value) :
    Frozen (oneTuple (σ := σ) xs) ((oneTuple xs).updObj 0 fun o => { o with slots := #[.none] }) :=
  frozen_updObj (f := fun o => { o with slots := #[.none] })
    (fun _ => ⟨rfl, fun _ h => h, fun fo h => ⟨fo, h, rfl⟩⟩) _
example (xs : Array Value) (o : Obj σ) : Frozen (oneTuple (σ := σ) xs) ((oneTuple xs).allocObj o) :=
  frozen_allocObj o _
example (w : World σ) : Frozen w w := Frozen.refl w

/-- A function payload named `f` with the code `c` and the captures' objects `fc`. -/
def fn (c : FuncCode σ) (fc : Option (Array Value) := some #[]) : FuncObj σ :=
  { code := c, name := "f", module := .none, freeCells := fc }

/-- A world whose only object is the function `fn c`. -/
def oneFunc (c : FuncCode σ) : World σ :=
  { store := ⟨#[⟨.none, none, #[], .func (fn c)⟩]⟩ }

-- A change of a function's code, which holds its defaults, is refused.
example (c c' : FuncCode σ) (hne : c' ≠ c) :
    ¬ Frozen (oneFunc c) ((oneFunc c).updObj 0 fun o =>
      { o with payload := .func (fn c') }) :=
  fun h => by
    obtain ⟨_, ho, -, -, hf⟩ := h 0 _ rfl
    cases Option.some.inj ho.symm
    obtain ⟨_, hfo, hcode⟩ := hf _ rfl
    cases hfo
    exact hne (Prod.mk.inj hcode).1
-- So is a change of its captures' objects, which its `__closure__` shows.
example (c : FuncCode σ) (cell : Value) :
    ¬ Frozen (oneFunc c) ((oneFunc c).updObj 0 fun o =>
      { o with payload := .func (fn c (some #[cell])) }) :=
  fun h => by
    obtain ⟨_, ho, -, -, hf⟩ := h 0 _ rfl
    cases Option.some.inj ho.symm
    obtain ⟨_, hfo, hcode⟩ := hf _ rfl
    cases hfo
    exact nomatch (Prod.mk.inj hcode).2

/-! ## `stateSet`'s write -/

-- Each state is written over a payload of its own kind.
example (a b c d p q r t : Value) :
    Prim.stateWrite (σ := σ) (.property a b c d) (.property p q r t) = .property a b c d := rfl
example (f g : Option Value) :
    Prim.stateWrite (σ := σ) (.classmethod f) (.classmethod g) = .classmethod f := rfl
example (f g : Option Value) :
    Prim.stateWrite (σ := σ) (.staticmethod f) (.staticmethod g) = .staticmethod f := rfl
example (b c : Option (SuperBinding Value)) :
    Prim.stateWrite (σ := σ) (.super b) (.super c) = .super b := rfl

-- Over a payload of another kind it is refused: a property's state over a tuple, a
-- `classmethod`'s over a class, a `staticmethod`'s over a `classmethod`, a `super` object's over a
-- `staticmethod`.
example (a b c d : Value) (xs : Array Value) :
    Prim.stateWrite (σ := σ) (.property a b c d) (.tuple xs) = .tuple xs := rfl
example (f : Option Value) (c : ClassObj) :
    Prim.stateWrite (σ := σ) (.classmethod f) (.cls c) = .cls c := rfl
example (f g : Option Value) :
    Prim.stateWrite (σ := σ) (.staticmethod f) (.classmethod g) = .classmethod g := rfl
example (b : Option (SuperBinding Value)) (f : Option Value) :
    Prim.stateWrite (σ := σ) (.super b) (.staticmethod f) = .staticmethod f := rfl

-- So the write keeps every tuple, while a constant write of a property does not: a payload writer
-- refuses it.
example (s : NewObj Value) : KeepsTuples (σ := σ) (Prim.stateWrite s) := by keeps_tuples
example (a b c d : Value) : ¬ KeepsTuples (σ := σ) (fun _ => .property a b c d) :=
  fun h => nomatch h #[]

-- A write of a function's other fields keeps its code; a write of other code does not, so no
-- payload writer takes it.
example (v : Value) : KeepsCode (σ := σ) (fun p => match p with
    | .func fo => .func { fo with annotations := some v }
    | p => p) := by keeps_code
example (c c' : FuncCode σ) (hne : c' ≠ c) :
    ¬ KeepsCode (σ := σ) (fun _ => .func (fn c')) :=
  fun h => by
    obtain ⟨_, hfo, hcode⟩ := h (fn c)
    cases hfo
    exact hne (Prod.mk.inj hcode).1

/-! ## Each primitive's code -/

-- Python's effects: `Same`, `ImmEq` and the bracket's marker, with `Frozen` as the step.
example : (spec (σ := σ)).same = Same := rfl
example : (spec (σ := σ)).immEq = ImmEq := rfl
example : (spec (σ := σ)).inCall = HasInCall.inCall := rfl
example : (spec (σ := σ)).step = Frozen := rfl

section
variable {ε : Eff} {E β : Type} [PyLang σ ε] (hs : Handles ε E) (s : Start)
  (ke : Value → Sem ε E β)

example (o : ObjData) (k : Value → Sem ε E β) :
    (Prim.alloc (σ := σ) o).1 hs s k ke =
      if o.cls.isImmClass then modelInvariant "an object of a class whose values are immediates"
      else (do
        let n ← modifyGetThe (ObjStore σ) fun st => (st.size, (st.alloc o.lift).1)
        k (.obj n)) := by
  unfold Prim.alloc; cases o.cls.isImmClass <;> rfl

example (cls : Value) (f : ObjId → ObjData) (k : Value → Sem ε E β) :
    (Prim.allocWith (σ := σ) cls f).1 hs s k ke =
      if cls.isImmClass then modelInvariant "an object of a class whose values are immediates"
      else (do
        let n ← modifyGetThe (ObjStore σ) fun st =>
          (st.size, (st.alloc ({ f st.size with cls } : ObjData).lift).1)
        k (.obj n)) := by
  unfold Prim.allocWith; cases cls.isImmClass <;> rfl

example (module name : String) (k : Option Value → Sem ε E β) :
    (Prim.globalGet (σ := σ) module name).1 hs s k ke = Prim.globalGetT module name k := rfl

example (id : ObjId) (args kwargs : Value) (k : Value → Sem ε E β) :
    (Prim.callClosure (σ := σ) id args kwargs).1 hs s k ke =
      Prim.callClosureT id args kwargs k ke := rfl

example {α : Type} (msg : String) (body : PyM σ .writes true α) (k : α → Sem ε E β) :
    (Prim.bracketed msg body).1 hs s k ke = (do
      let d ← modifyGetThe Depth fun d => (d, { d with bracket := d.bracket + 1 })
      let r ← HasBracket.bracket msg
        (body.1 hs s (fun a => .ret (Except.ok a)) (fun x => .ret (Except.error x)))
      modifyThe Depth fun _ => d
      contOf k ke r) := rfl

example {e : Level} {fr : Bool} {α : Type} (hnp0 : e ≠ .pure) (n : Nat) (body : PyM σ e fr α)
    (k : α → Sem ε E β) :
    (Prim.withDepth hnp0 n body).1 hs s k ke = (do
      let d ← getThe Depth
      if cDepthLimit < d.c + n then semanticGap s!"a C recursion depth over {cDepthLimit}" else
      modifyThe Depth fun d' => { d' with c := d.c + n }
      body.1 hs s (fun a => do modifyThe Depth fun d' => { d' with c := d.c }; k a)
        (fun x => do modifyThe Depth fun d' => { d' with c := d.c }; ke x)) := rfl

example {e : Level} {fr : Bool} {α : Type} (hnp0 : e ≠ .pure) (n : Nat) (body : PyM σ e fr α)
    (k : α → Sem ε E β) :
    (Prim.withPyDepth hnp0 n body).1 hs s k ke = (do
      let d ← getThe Depth
      if Prim.pyDepthLimit < d.py + n then
        semanticGap s!"Python call depth over {Prim.pyDepthLimit}" else
      modifyThe Depth fun d' => { d' with py := d.py + n }
      body.1 hs s (fun a => do modifyThe Depth fun d' => { d' with py := d.py }; k a)
        (fun x => do modifyThe Depth fun d' => { d' with py := d.py }; ke x)) := rfl

example {e : Level} {fr : Bool} {α : Type} (hnp0 : e ≠ .pure) (key : ReprKey)
    (body : PyM σ e fr α) (k : α → Sem ε E β) :
    (Prim.withRepr hnp0 key body).1 hs s k ke = (do
      let g ← modifyGetThe ReprGuard fun g => (g, { active := g.active.push key })
      body.1 hs s (fun a => do modifyThe ReprGuard fun _ => g; k a)
        (fun x => do modifyThe ReprGuard fun _ => g; ke x)) := rfl

example (v : Value) (k : Unit → Sem ε E β) :
    (Prim.setHandled (σ := σ) v).1 hs s k ke = (do modifyThe Handled fun _ => ⟨v⟩; k ()) := rfl

example (text : String) (k : Unit → Sem ε E β) :
    (Prim.writeOut (σ := σ) text).1 hs s k ke =
      (do modifyThe Output fun o => ⟨o.pieces.push text⟩; k ()) := rfl

example (id : ObjId) (f : ObjPayload σ → ObjPayload σ) (hf : KeepsClosures f) (ht : KeepsTuples f)
    (hc : KeepsCode f) (k : Unit → Sem ε E β) :
    (Prim.modifyOwnPayload id f hf ht hc).1 hs s k ke =
      if s.storeSize ≤ id then do
        modifyThe (ObjStore σ) fun st => st.update id fun o => { o with payload := f o.payload }
        k ()
      else modelInvariant "a write to an object older than the operation" := rfl

example (id : ObjId) (f : ObjPayload σ → ObjPayload σ) (hf : KeepsClosures f) (ht : KeepsTuples f)
    (hc : KeepsCode f) (k : Unit → Sem ε E β) :
    (Prim.modifyPayload id f hf ht hc).1 hs s k ke = (do
      modifyThe (ObjStore σ) fun st => st.update id fun o => { o with payload := f o.payload }
      k ()) := rfl

example (id : ObjId) (f : Obj σ → Obj σ)
    (hf : ∀ o, ∀ l ∈ Refs.refs (σ := σ) (f o), l ∈ Refs.refs (σ := σ) o)
    (ht : ∀ o, Obj.Frozen o (f o))
    (k : Unit → Sem ε E β) :
    (Prim.modifyObj id f hf ht).1 hs s k ke =
      (do modifyThe (ObjStore σ) fun st => st.update id f; k ()) := rfl

example (name : String) (v : Value) (k : Unit → Sem ε E β) :
    (Prim.moduleAdd (σ := σ) name v).1 hs s k ke = match v with
      | .obj id => do
        let m ← getThe (Modules σ)
        if (m.map[name]?).isSome then modelInvariant s!"module {name} is already in the table"
        else do
          modifyThe (Modules σ) fun m => m.addNew name id
          k ()
      | _ => modelInvariant "a module that is not an object" := by
  cases v with
  | obj id =>
    unfold Prim.moduleAdd; dsimp only [bind, PyM.bind', Prim.modulesGet]; congr 1; funext m
    cases (m.map[name]?).isSome <;> rfl
  | _ => rfl

end

end StrataPython.Dyn.Sem.FrozenTest
