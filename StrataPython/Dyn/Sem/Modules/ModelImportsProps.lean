/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataDyn.Exec.Effects

set_option autoImplicit false

/-!
# The lemmas of the model modules' imports

With no model module, every call of a built-in reads as the call of the table before model
modules, at every continuation (`callBuiltinRun_read_empty`); this is the erasure for each call,
not a statement about whole runs.

* The module table's two writers keep the run's model table (`Modules.withCell_models`,
  `Modules.addNew_models`, in `WorldProps.lean`); with the walk in `TableCert.lean`, by which no
  operation makes a module table otherwise, every state of a run holds the model table of its start
  (`modelStart`).
* `Assembly.implsWith_empty`: with no model module, the run's bodies are `Assembly.impls`.
* `callBuiltinRun_hook`, `callBuiltinRun_of_not_hook`: the call of an import hook reads the world's
  model table, an update that keeps the world, then calls with `Assembly.implsWith` it; every
  other call is the call with `Assembly.impls`.
* `callBuiltinRun_read_empty`: so from a state whose model table lists no module, every call of a
  built-in reads as the call with `Assembly.impls`, the table before model modules, at every
  continuation.

And a model module's hook never raises, and doesn't stop at a state whose model table lists the
module, as every state of a run that imports it does (`modelStart_attrsOf`):

* `importModel_noRaise`: the hook never raises, at any state: its tree doesn't depend on its
  exception continuation (`PyM.NoRaise`).
* `importModel_read`: from a state whose module table doesn't hold the module and whose model table
  gives the module's attributes, the hook doesn't stop either: it reads to the module it makes
  (`PyM.ReadsTo`), whose attributes are `__name__` and those of the table, and which joins the
  module table.

The reading is `Effects.Reading.read`, the model of how the machine answers a rule's requests.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects StrataPython.Dyn

public section

/-! ## With no model module -/

/-- A part joined with one that fills nothing is the part itself. -/
private theorem Impls.join_of_none (a b : Impls) (hf : ∀ x, b.function x = none)
    (hm : ∀ t n, b.method t n = none) (hn : ∀ k, b.native k = none) : a.join b = a := by
  have orElse_none {β : Type 2} (x : Option β) : (x.orElse fun _ => none) = x := by cases x <;> rfl
  cases a
  simp only [Impls.join, hf, hm, hn, orElse_none]

/-- **With no model module, the run's bodies are those before model modules.** -/
theorem Assembly.implsWith_empty {t : ModelTable} (h : t.modules = #[]) :
    Assembly.implsWith t = Assembly.impls := by
  refine Impls.join_of_none _ _ (fun _ => rfl) (fun t n => ?_) (fun _ => rfl)
  cases t <;> simp [Modules.modelImports, h]

section
variable {σ : Type} [Store σ] [Decode σ]

/-- Every call but an import hook's is the call with `Assembly.impls`. -/
theorem callBuiltinRun_of_not_hook {n : Nat} {f args kwargs : Value} (hf : f.isImportHook = false) :
    callBuiltinRun (σ := σ) n f args kwargs = callBuiltinWith Assembly.impls n f args kwargs := by
  simp [callBuiltinRun, hf]

/-- **The call of an import hook** reads the world's model table, an update that keeps the world,
then calls with the bodies of `Assembly.implsWith` it. -/
theorem callBuiltinRun_hook {n : Nat} {f args kwargs : Value} (hf : f.isImportHook = true)
    {ε : Eff} {E : Type} [PyLang σ ε] (hs : Handles ε E) (s : Start) {β : Type}
    (k : Value → Sem ε E β) (ke : Value → Sem ε E β) :
    (callBuiltinRun (σ := σ) n f args kwargs).1 hs s k ke =
      Sem.update fun w => (w, (callBuiltinWith (Assembly.implsWith (HasPart.get w : Modules σ).models)
        n f args kwargs).1 hs s k ke) := by
  simp only [callBuiltinRun, hf, ↓reduceIte]
  rfl

end

section
variable [Decode Run]

/-- **From a state whose model table lists no module, every call of a built-in reads as the call
with `Assembly.impls`**, at every continuation: the runs of the two are the same. -/
theorem callBuiltinRun_read_empty {rs : List (List Ty × Ty)} {ps : List (List Ty)} {S R : Type}
    (env : Reading.Env (Dec Run) (World Run) rs) (oracle : Nat → Nat) (tg : Tags Run)
    (hs : @Handles (BEff Run rs) (Out (Dec Run) ps S)) (s : Start)
    (k ke : Value → BTree Run rs ps S R) (n : Nat) (f args kwargs : Value) (d : Nat)
    (h : Reading.RHeap (Dec Run)) (w : World Run) (hw : w.modules.models.modules = #[]) :
    Reading.read env oracle (treeOf (callBuiltinRun n f args kwargs).1 rs ps S tg hs s k ke) d h w =
      Reading.read env oracle
        (treeOf (callBuiltinWith Assembly.impls n f args kwargs).1 rs ps S tg hs s k ke) d h w := by
  cases hf : f.isImportHook
  · rw [callBuiltinRun_of_not_hook hf]
  · simp only [treeOf]
    rw [@callBuiltinRun_hook Run _ _ n f args kwargs hf (BEff Run rs) _ (bInst rs tg)]
    rw [Reading.read, Reading.read.after]
    erw [Assembly.implsWith_empty hw]

end

/-! ## A model module's hook can't fail -/

section
variable {σ : Type} [Store σ] [Decode σ]

/-- **`x` never raises**: its tree doesn't depend on its exception continuation. -/
def PyM.NoRaise {e : Level} {fr : Bool} {α : Type} (x : PyM σ e fr α) : Prop :=
  ∀ (ε : Eff) (E : Type) [PyLang σ ε] (hs : Handles ε E) (s : Start) (β : Type)
    (k : α → Sem ε E β) (ke ke' : Value → Sem ε E β), x.1 hs s k ke = x.1 hs s k ke'

namespace PyM.NoRaise
variable {e : Level} {fr : Bool} {α β : Type}

/-- A result never raises. -/
private theorem pure (a : α) : (Pure.pure a : PyM σ e fr α).NoRaise := by
  unfold PyM.NoRaise; intros; rfl

/-- A bind of computations that never raise never raises. -/
private theorem bind {x : PyM σ e fr α} {f : α → PyM σ e fr β} (hx : x.NoRaise) (hf : ∀ a, (f a).NoRaise) :
    (x >>= f).NoRaise := by
  intro ε E _ hs s γ k ke ke'
  show x.1 hs s (fun a => (f a).1 hs s k ke) ke = x.1 hs s (fun a => (f a).1 hs s k ke') ke'
  rw [funext fun a => hf a ε E hs s γ k ke ke']
  exact hx ε E hs s γ _ ke ke'

/-- A gap stops, and doesn't raise. -/
private theorem gap (msg : String) : (PyM.gap msg : PyM σ e fr α).NoRaise := by
  unfold PyM.NoRaise; intros; rfl

/-- A model-invariant gap stops, and doesn't raise. -/
private theorem failure (msg : String) : (PyM.failure msg : PyM σ e fr α).NoRaise := by
  unfold PyM.NoRaise; intros; rfl

/-- A choice between computations that never raise never raises. -/
private theorem ite {c : Prop} [Decidable c] {x y : PyM σ e fr α} (hx : x.NoRaise) (hy : y.NoRaise) :
    (if c then x else y).NoRaise := by
  split <;> assumption

end PyM.NoRaise

/-- **A model module's hook never raises.** -/
theorem importModel_noRaise (module : String) (self args kwargs : Value) :
    (Modules.importModel (m := PyM σ .writes true) module self args kwargs).NoRaise := by
  have prim {e : Level} {α : Type} (x : PyM σ e true α) {he : e.le .writes} (hx : x.NoRaise) :
      (x.relax.lift he : PyM σ .writes true α).NoRaise := hx
  unfold Modules.importModel
  refine PyM.NoRaise.bind (fun _ _ _ _ _ _ _ _ _ => rfl) fun own => ?_
  cases own with
  | none => exact PyM.NoRaise.gap _
  | some own =>
    refine PyM.NoRaise.bind (prim _ fun _ _ _ _ _ _ _ _ _ => rfl) fun mod => ?_
    refine PyM.NoRaise.bind (prim _ ?_) fun _ => PyM.NoRaise.pure _
    unfold Prim.moduleAdd
    split
    · refine PyM.NoRaise.bind (fun _ _ _ _ _ _ _ _ _ => rfl) fun m => ?_
      dsimp only
      exact PyM.NoRaise.ite (PyM.NoRaise.bind (PyM.NoRaise.failure _) fun _ _ _ _ _ _ _ _ _ _ => rfl)
        fun _ _ _ _ _ _ _ _ _ => rfl
    · exact PyM.NoRaise.failure _

end

section
variable [Decode Run]

/-- **`x` reads to `a`**: from the heap `h` and the world `w`, at the tags `tg`, a reading of `x`'s
tree at every continuation is the reading of the continuation at `a`, from `h` and the world `w'`:
it neither raises nor stops on the way. -/
def PyM.ReadsTo {e : Level} {fr : Bool} {α : Type} (x : PyM Run e fr α) (tg : Tags Run)
    (h : Reading.RHeap (Dec Run)) (w : World Run) (a : α) (w' : World Run) : Prop :=
  ∀ (rs : List (List Ty × Ty)) (ps : List (List Ty)) (S R : Type)
    (env : Reading.Env (Dec Run) (World Run) rs) (oracle : Nat → Nat)
    (hs : @Handles (BEff Run rs) (Out (Dec Run) ps S)) (s : Start)
    (k : α → BTree Run rs ps S R) (ke : Value → BTree Run rs ps S R) (d : Nat),
    Reading.read env oracle (treeOf x.1 rs ps S tg hs s k ke) d h w =
      Reading.read env oracle (k a) d h w'

namespace PyM.ReadsTo
variable {e : Level} {fr : Bool} {α β : Type} {tg : Tags Run} {h : Reading.RHeap (Dec Run)}

/-- A result reads to itself, keeping the world. -/
private theorem pure {w : World Run} (a : α) : (Pure.pure a : PyM Run e fr α).ReadsTo tg h w a w := by
  unfold PyM.ReadsTo; intros; rfl

/-- A bind reads to what its continuation reads to, from where its first part ends. -/
private theorem bind {w w₁ w₂ : World Run} {x : PyM Run e fr α} {f : α → PyM Run e fr β} {a : α} {b : β}
    (hx : x.ReadsTo tg h w a w₁) (hf : (f a).ReadsTo tg h w₁ b w₂) :
    (x >>= f).ReadsTo tg h w b w₂ := by
  intro rs ps S R env oracle hs s k ke d
  exact (hx rs ps S R env oracle hs s _ ke d).trans (hf rs ps S R env oracle hs s k ke d)

/-- A primitive at the record's level reads as the primitive. -/
private theorem prim {e' : Level} {he : e.le e'} {w w' : World Run} {x : PyM Run e true α} {a : α}
    (hx : x.ReadsTo tg h w a w') : (x.relax.lift he : PyM Run e' fr α).ReadsTo tg h w a w' := hx

/-- The read of a model module's attributes gives the model table's. -/
private theorem modelAttrs_read {w : World Run} {module : String} :
    (PyReads.modelAttrs (m := PyM Run .writes true) module).ReadsTo tg h w
      (w.modules.models.attrsOf module) w := by
  intro rs ps S R env oracle hs s k ke d
  rfl

/-- A new module object is the store's next object, in the store grown by it. -/
private theorem allocObj_module {w : World Run} {name : String} {gapped : Array String} {wg : Bool}
    {attrs : Array (String × Value)} :
    (Prim.allocObj (σ := Run) (.builtin .module) (.module name gapped wg attrs)).ReadsTo tg h w
      (.obj w.store.size)
      { w with store := (w.store.alloc (ObjG.lift
          ⟨.builtin .module, none, #[], .module ⟨name, gapped, wg, .made attrs⟩⟩)).1 } := by
  intro rs ps S R env oracle hs s k ke d
  rfl

/-- Adding a module that the table lacks adds its entry. -/
private theorem moduleAdd_new {w : World Run} {name : String} {id : ObjId} (hn : w.modules.map[name]? = none) :
    (Prim.moduleAdd (σ := Run) name (.obj id)).ReadsTo tg h w ()
      { w with modules := w.modules.addNew name id } := by
  unfold Prim.moduleAdd
  refine bind (a := w.modules) (w₁ := w) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) ?_
  simp only [hn, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  intro rs ps S R env oracle hs s k ke d
  rfl

end PyM.ReadsTo

/-- **A model module's hook never raises and never stops with a gap**, from a state whose module
table doesn't hold the module and whose model table gives the module's attributes `own`: it reads
to the module it makes, the store's next object, whose attributes are `__name__` and `own`, and
which joins the module table. -/
theorem importModel_read {tg : Tags Run} {h : Reading.RHeap (Dec Run)} {w : World Run}
    {module : String} {own : Array (String × Value)} {self args kwargs : Value}
    (hnew : w.modules.map[module]? = none) (hown : w.modules.models.attrsOf module = some own) :
    (Modules.importModel (m := PyM Run .writes true) module self args kwargs).ReadsTo
      tg h w (.obj w.store.size)
      { w with
        store := (w.store.alloc (ObjG.lift ⟨.builtin .module, none, #[], .module
          ⟨module, #["__getattr__"], true,
            .made (("__name__", Value.str (.ofString module)) :: own.toList).toArray⟩⟩)).1
        modules := w.modules.addNew module w.store.size } := by
  unfold Modules.importModel
  refine PyM.ReadsTo.bind (PyM.ReadsTo.modelAttrs_read) ?_
  simp only [hown]
  refine PyM.ReadsTo.bind (PyM.ReadsTo.prim PyM.ReadsTo.allocObj_module) ?_
  refine PyM.ReadsTo.bind (PyM.ReadsTo.prim (PyM.ReadsTo.moduleAdd_new hnew)) ?_
  exact PyM.ReadsTo.pure _

end

end

end StrataPython.Dyn.Sem
