/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Cover

set_option autoImplicit false

/-!
# The algebra of coverage

What every transform's proof uses of `Covers`, over systems at their own universes, so Dyn's
systems compose with Core's, whose entries are in `Type 1`:

* **Composition** (`Covers.trans`, `CoversExact.trans`): coverage composes along relational
  composition of the entry relations, the completion relations and the supports.
* **Per-site support** (`Covers.site`): an owed obligation fails from no admitted source entry if
  no obligation of its support fails from an admitted target entry; supports compose, so a site
  is followed down a chain of passes.
* **The exact completion clause** (`CoversExact`): plain coverage lets an owed target failure
  answer a source completion, so a target that only fails covers every source
  (`Covers.ofFails`); an exact pass states that every completion has a related completion.  Both
  compose and weaken (`CoversExact.trans`, `Covers.mono`, `CoversExact.mono`).
* **Exactness where a predicate selects** (`CoversExactWhere`): coverage, exact at the
  completions the predicate selects, so an approximating pass excuses the entries where its
  approximation shows; exact coverage is its instance at every completion
  (`CoversExactWhere.exact_iff`, `CoversExact.toWhere`), plain coverage its instance at none
  (`Covers.toWhere`), and it weakens and composes (`CoversExactWhere.mono`,
  `CoversExactWhere.trans`).
* **More obligations, fewer entries, fewer owed** (`Sys.watch`, `Sys.restrict`, `Sys.trusting`):
  a system with obligations beside its own (a pass's own checks, say), one admitting fewer
  entries (an analysis's premises), and one owing fewer obligations (the trusted ones); coverage
  lifts to the watched obligations (`Covers.watch`), with no support for one that never fails
  (`Covers.watch_never`), and from a watched source into a system without them
  (`Covers.watch_into`, `CoversExactWhere.watch_into`); restricting the source keeps coverage
  (`Covers.restrict_left`), and restricting both sides keeps coverage and exactness where every
  admitted target entry related to a selected source entry is selected (`Covers.restrict`,
  `CoversExactWhere.restrict`, `CoversExact.restrict`); trusting in the source keeps coverage
  (`Covers.trusting_left`), and so does trusting in the target where no support of an owed
  obligation is trusted and every completion is answered by a related completion or an untrusted
  owed failure (`Covers.trusting_right`), which exact coverage gives (`CoversExact.trusting_right`).
-/

namespace Strata.Dyn.ContractSem

@[expose] public section

universe u₁ u₂ u₃

/-! ## Relational composition -/

/-- `r` then `s`. -/
def RelComp {X : Sort u₁} {Y : Sort u₂} {Z : Sort u₃} (r : X → Y → Prop) (s : Y → Z → Prop) :
    X → Z → Prop :=
  fun x z => ∃ y, r x y ∧ s y z

/-! ## Coverage with the exact completion clause -/

/-- **Exact safety coverage** from `A` to `B`: coverage whose completion clause has no
alternative: every completion from an admitted `A` entry has, from a related admitted `B` entry,
a related completion. -/
structure CoversExact (A B : Sys) (re : A.Entry → B.Entry → Prop) (ro : A.Out → B.Out → Prop)
    (support : A.Obl → B.Obl → Prop) : Prop where
  entry : ∀ d, A.admitted d → ∃ e, re d e ∧ B.admitted e
  owed : ∀ o o', A.owed o → support o o' → B.owed o'
  fails : ∀ d o, A.admitted d → A.owed o → A.fails d o →
    ∃ e, re d e ∧ B.admitted e ∧ ∃ o', support o o' ∧ B.fails e o'
  done : ∀ d x, A.admitted d → A.done d x → ∃ e, re d e ∧ B.admitted e ∧ ∃ y, B.done e y ∧ ro x y

variable {A B C : Sys}

/-- Exact coverage is coverage. -/
theorem CoversExact.covers {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
    {support : A.Obl → B.Obl → Prop} (h : CoversExact A B re ro support) :
    Covers A B re ro support where
  entry := h.entry
  owed := h.owed
  fails := h.fails
  done d x hd hx :=
    let ⟨e, he, hae, y, hy, hxy⟩ := h.done d x hd hx
    ⟨e, he, hae, .inl ⟨y, hy, hxy⟩⟩

/-- **Coverage with the exact completion clause is exact coverage.** -/
theorem CoversExact.of_covers {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
    {support : A.Obl → B.Obl → Prop} (h : Covers A B re ro support)
    (hx : ∀ d x, A.admitted d → A.done d x →
      ∃ e, re d e ∧ B.admitted e ∧ ∃ y, B.done e y ∧ ro x y) :
    CoversExact A B re ro support :=
  ⟨h.entry, h.owed, h.fails, hx⟩

/-- **A target that only fails covers every source**: if some admitted target entry has an owed
obligation that fails, coverage holds to it from any system, at the total entry relation and the
support that names that obligation.  The reason for `CoversExact`. -/
theorem Covers.ofFails {ro : A.Out → B.Out → Prop} {e₀ : B.Entry} {o₀ : B.Obl}
    (ha : B.admitted e₀) (ho : B.owed o₀) (hf : B.fails e₀ o₀) :
    Covers A B (fun _ _ => True) ro (fun _ o' => o' = o₀) where
  entry _ _ := ⟨e₀, trivial, ha⟩
  owed _ _ _ h := h ▸ ho
  fails _ _ _ _ _ := ⟨e₀, trivial, ha, o₀, rfl, hf⟩
  done _ _ _ _ := ⟨e₀, trivial, ha, .inr ⟨o₀, ho, hf⟩⟩

/-! ## Composition -/

section
variable {re₁ : A.Entry → B.Entry → Prop} {ro₁ : A.Out → B.Out → Prop}
  {s₁ : A.Obl → B.Obl → Prop} {re₂ : B.Entry → C.Entry → Prop} {ro₂ : B.Out → C.Out → Prop}
  {s₂ : B.Obl → C.Obl → Prop}

/-- **Coverage composes**, along relational composition of the entries, the completions and the
supports.  A completion answered by an owed failure in the middle is answered by an owed failure
of its support at the end. -/
theorem Covers.trans (h₁ : Covers A B re₁ ro₁ s₁) (h₂ : Covers B C re₂ ro₂ s₂) :
    Covers A C (RelComp re₁ re₂) (RelComp ro₁ ro₂) (RelComp s₁ s₂) where
  entry d hd :=
    let ⟨e, he, hae⟩ := h₁.entry d hd
    let ⟨f, hf, haf⟩ := h₂.entry e hae
    ⟨f, ⟨e, he, hf⟩, haf⟩
  owed o o'' ho := fun ⟨o', h₁₂, h₂₃⟩ => h₂.owed o' o'' (h₁.owed o o' ho h₁₂) h₂₃
  fails d o hd ho hf :=
    let ⟨e, he, hae, o', hs, hfe⟩ := h₁.fails d o hd ho hf
    let ⟨f, hef, haf, o'', hs', hff⟩ := h₂.fails e o' hae (h₁.owed o o' ho hs) hfe
    ⟨f, ⟨e, he, hef⟩, haf, o'', ⟨o', hs, hs'⟩, hff⟩
  done d x hd hx := by
    obtain ⟨e, he, hae, h | ⟨o', ho', hfo⟩⟩ := h₁.done d x hd hx
    · obtain ⟨y, hy, hxy⟩ := h
      obtain ⟨f, hef, haf, h' | ⟨o'', ho'', hfo''⟩⟩ := h₂.done e y hae hy
      · obtain ⟨z, hz, hyz⟩ := h'
        exact ⟨f, ⟨e, he, hef⟩, haf, .inl ⟨z, hz, y, hxy, hyz⟩⟩
      · exact ⟨f, ⟨e, he, hef⟩, haf, .inr ⟨o'', ho'', hfo''⟩⟩
    · obtain ⟨f, hef, haf, o'', hs', hff⟩ := h₂.fails e o' hae ho' hfo
      exact ⟨f, ⟨e, he, hef⟩, haf, .inr ⟨o'', h₂.owed o' o'' ho' hs', hff⟩⟩

/-- **Exact coverage composes.** -/
theorem CoversExact.trans (h₁ : CoversExact A B re₁ ro₁ s₁) (h₂ : CoversExact B C re₂ ro₂ s₂) :
    CoversExact A C (RelComp re₁ re₂) (RelComp ro₁ ro₂) (RelComp s₁ s₂) where
  entry := (h₁.covers.trans h₂.covers).entry
  owed := (h₁.covers.trans h₂.covers).owed
  fails := (h₁.covers.trans h₂.covers).fails
  done d x hd hx :=
    let ⟨e, he, hae, y, hy, hxy⟩ := h₁.done d x hd hx
    let ⟨f, hef, haf, z, hz, hyz⟩ := h₂.done e y hae hy
    ⟨f, ⟨e, he, hef⟩, haf, z, hz, y, hxy, hyz⟩

end

/-- **Coverage is monotone** in its relations. -/
theorem Covers.mono {re re' : A.Entry → B.Entry → Prop} {ro ro' : A.Out → B.Out → Prop}
    {s s' : A.Obl → B.Obl → Prop} (h : Covers A B re ro s) (hre : ∀ d e, re d e → re' d e)
    (hro : ∀ x y, ro x y → ro' x y) (hs : ∀ o o', s o o' → s' o o')
    (hs' : ∀ o o', A.owed o → s' o o' → B.owed o') : Covers A B re' ro' s' where
  entry d hd := let ⟨e, he, hae⟩ := h.entry d hd; ⟨e, hre _ _ he, hae⟩
  owed := hs'
  fails d o hd ho hf :=
    let ⟨e, he, hae, o', hso, hfe⟩ := h.fails d o hd ho hf
    ⟨e, hre _ _ he, hae, o', hs _ _ hso, hfe⟩
  done d x hd hx := by
    obtain ⟨e, he, hae, h' | h'⟩ := h.done d x hd hx
    · obtain ⟨y, hy, hxy⟩ := h'
      exact ⟨e, hre _ _ he, hae, .inl ⟨y, hy, hro _ _ hxy⟩⟩
    · exact ⟨e, hre _ _ he, hae, .inr h'⟩

/-- **Exact coverage is monotone** in its relations. -/
theorem CoversExact.mono {re re' : A.Entry → B.Entry → Prop} {ro ro' : A.Out → B.Out → Prop}
    {s s' : A.Obl → B.Obl → Prop} (h : CoversExact A B re ro s) (hre : ∀ d e, re d e → re' d e)
    (hro : ∀ x y, ro x y → ro' x y) (hs : ∀ o o', s o o' → s' o o')
    (hs' : ∀ o o', A.owed o → s' o o' → B.owed o') : CoversExact A B re' ro' s' :=
  .of_covers (h.covers.mono hre hro hs hs') fun d x hd hx =>
    let ⟨e, he, hae, y, hy, hxy⟩ := h.done d x hd hx
    ⟨e, hre _ _ he, hae, y, hy, hro _ _ hxy⟩

/-! ## Per-site support -/

/-- **Per-site safety**: an owed obligation of `A` fails from no admitted entry if no obligation
of its support fails from an admitted `B` entry.  `Covers.safe` is its instance at every
obligation. -/
theorem Covers.site {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
    {support : A.Obl → B.Obl → Prop} (h : Covers A B re ro support) {o : A.Obl} (ho : A.owed o)
    (hB : ∀ e o', B.admitted e → support o o' → ¬ B.fails e o') :
    ∀ d, A.admitted d → ¬ A.fails d o := by
  intro d hd hf
  obtain ⟨e, -, hae, o', hs, hfe⟩ := h.fails d o hd ho hf
  exact hB e o' hae hs hfe

/-! ## The exact completion clause where a predicate selects -/

/-- **Coverage exact where `P` selects**: coverage, and every completion `x` from
an admitted `A` entry `d` with `P d x` has, from a related admitted `B` entry, a related
completion.  `CoversExact` is its instance at every completion (`CoversExactWhere.exact_iff`);
an approximating pass excuses the entries where its approximation shows, at
`fun d _ => ¬ excuse d` (an entry where an obligation the pass adds fails, say). -/
structure CoversExactWhere (A B : Sys) (re : A.Entry → B.Entry → Prop) (ro : A.Out → B.Out → Prop)
    (support : A.Obl → B.Obl → Prop) (P : A.Entry → A.Out → Prop) : Prop where
  covers : Covers A B re ro support
  done : ∀ d x, A.admitted d → A.done d x → P d x →
    ∃ e, re d e ∧ B.admitted e ∧ ∃ y, B.done e y ∧ ro x y

section
variable {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
  {support : A.Obl → B.Obl → Prop} {P Q : A.Entry → A.Out → Prop}

/-- **Exact coverage is exactness everywhere.** -/
theorem CoversExactWhere.exact_iff :
    CoversExactWhere A B re ro support (fun _ _ => True) ↔ CoversExact A B re ro support :=
  ⟨fun h => .of_covers h.covers fun d x hd hx => h.done d x hd hx trivial,
    fun h => ⟨h.covers, fun d x hd hx _ => h.done d x hd hx⟩⟩

/-- Exact coverage is exact where any predicate selects. -/
theorem CoversExact.toWhere (h : CoversExact A B re ro support) :
    CoversExactWhere A B re ro support P :=
  ⟨h.covers, fun d x hd hx _ => h.done d x hd hx⟩

/-- Coverage is exact where nothing is selected. -/
theorem Covers.toWhere (h : Covers A B re ro support) :
    CoversExactWhere A B re ro support (fun _ _ => False) :=
  ⟨h, fun _ _ _ _ h => h.elim⟩

/-- **Exactness where `P` selects is exactness where any stronger predicate selects.** -/
theorem CoversExactWhere.mono (h : CoversExactWhere A B re ro support P)
    (hQP : ∀ d x, A.admitted d → A.done d x → Q d x → P d x) :
    CoversExactWhere A B re ro support Q :=
  ⟨h.covers, fun d x hd hx hq => h.done d x hd hx (hQP d x hd hx hq)⟩

end

section
variable {re₁ : A.Entry → B.Entry → Prop} {ro₁ : A.Out → B.Out → Prop}
  {s₁ : A.Obl → B.Obl → Prop} {re₂ : B.Entry → C.Entry → Prop} {ro₂ : B.Out → C.Out → Prop}
  {s₂ : B.Obl → C.Obl → Prop} {P : A.Entry → A.Out → Prop} {Q : B.Entry → B.Out → Prop}

/-- **Exactness where selected composes**, the first pass's selection carried to the second's
along the related entries and completions it gives. -/
theorem CoversExactWhere.trans (h₁ : CoversExactWhere A B re₁ ro₁ s₁ P)
    (h₂ : CoversExactWhere B C re₂ ro₂ s₂ Q)
    (hPQ : ∀ d x e y, A.admitted d → A.done d x → P d x → re₁ d e → B.admitted e → B.done e y →
      ro₁ x y → Q e y) :
    CoversExactWhere A C (RelComp re₁ re₂) (RelComp ro₁ ro₂) (RelComp s₁ s₂) P where
  covers := h₁.covers.trans h₂.covers
  done d x hd hx hp :=
    let ⟨e, he, hae, y, hy, hxy⟩ := h₁.done d x hd hx hp
    let ⟨f, hef, haf, z, hz, hyz⟩ := h₂.done e y hae hy (hPQ d x e y hd hx hp he hae hy hxy)
    ⟨f, ⟨e, he, hef⟩, haf, z, hz, y, hxy, hyz⟩

end

/-! ## More obligations, fewer entries, fewer owed -/

/-- **`A` with the obligations `W` beside its own**, failing by `wfails` and owed by `wowed`. -/
def Sys.watch (A : Sys) (W : Type) (wfails : A.Entry → W → Prop) (wowed : W → Prop) : Sys where
  Entry := A.Entry
  Out := A.Out
  Obl := A.Obl ⊕ W
  admitted := A.admitted
  done := A.done
  fails d o := Sum.elim (A.fails d) (wfails d) o
  owed o := Sum.elim A.owed wowed o

/-- **`A` admitting only the entries `P` holds of**: an analysis's premises about its entries. -/
def Sys.restrict (A : Sys) (P : A.Entry → Prop) : Sys :=
  { A with admitted := fun d => A.admitted d ∧ P d }

/-- **`A` owing all but the trusted obligations.** -/
def Sys.trusting (A : Sys) (trusted : A.Obl → Prop) : Sys :=
  { A with owed := fun o => A.owed o ∧ ¬ trusted o }

section
variable {A B : Sys} {re : A.Entry → B.Entry → Prop} {ro : A.Out → B.Out → Prop}
  {support : A.Obl → B.Obl → Prop}

/-- The support of the augmented systems: an obligation of `A` by its own support, a watched one
by `wsupport`. -/
def watchSupport {V W : Type} (support : A.Obl → B.Obl → Prop) (wsupport : V → B.Obl ⊕ W → Prop) :
    A.Obl ⊕ V → B.Obl ⊕ W → Prop :=
  fun o o' => Sum.elim (fun a => ∃ b, o' = .inl b ∧ support a b) (fun v => wsupport v o') o

/-- **Coverage lifts to watched obligations**: a watched obligation of `A` is supported by
obligations of `B` (its own or watched ones); every owed watched obligation that fails from an
admitted entry has an owed support failing from a related admitted entry. -/
theorem Covers.watch {V W : Type} {vf : A.Entry → V → Prop} {vo : V → Prop}
    {wf : B.Entry → W → Prop} {wo : W → Prop} (h : Covers A B re ro support)
    (wsupport : V → B.Obl ⊕ W → Prop)
    (hown : ∀ v o', vo v → wsupport v o' → (B.watch W wf wo).owed o')
    (hfails : ∀ d v, A.admitted d → vo v → vf d v →
      ∃ e, re d e ∧ B.admitted e ∧ ∃ o', wsupport v o' ∧ (B.watch W wf wo).fails e o') :
    Covers (A.watch V vf vo) (B.watch W wf wo) re ro (watchSupport support wsupport) where
  entry := h.entry
  owed o o' ho hs := by
    cases o with
    | inl a => obtain ⟨b, rfl, hb⟩ := hs; exact h.owed a b ho hb
    | inr v => exact hown v o' ho hs
  fails d o hd ho hf := by
    cases o with
    | inl a =>
      obtain ⟨e, hre, he, b, hb, hfb⟩ := h.fails d a hd ho hf
      exact ⟨e, hre, he, .inl b, ⟨b, rfl, hb⟩, hfb⟩
    | inr v => exact hfails d v hd ho hf
  done d x hd hx := by
    obtain ⟨e, hre, he, hy⟩ := h.done d x hd hx
    refine ⟨e, hre, he, hy.imp id fun ⟨o', ho', hf⟩ => ⟨.inl o', ho', hf⟩⟩

/-- **A watched obligation that never fails from an admitted entry needs no support.** -/
theorem Covers.watch_never {V W : Type} {vf : A.Entry → V → Prop} {vo : V → Prop}
    {wf : B.Entry → W → Prop} {wo : W → Prop} (h : Covers A B re ro support)
    (hnever : ∀ d v, A.admitted d → vo v → ¬ vf d v) :
    Covers (A.watch V vf vo) (B.watch W wf wo) re ro (watchSupport support fun _ _ => False) :=
  Covers.watch h (fun _ _ => False) (fun _ _ _ h => h.elim)
    (fun d v hd hv hf => (hnever d v hd hv hf).elim)

/-! ### Fewer entries -/

/-- **Restricting the source** keeps coverage. -/
theorem Covers.restrict_left (h : Covers A B re ro support) (P : A.Entry → Prop) :
    Covers (A.restrict P) B re ro support where
  entry d hd := h.entry d hd.1
  owed := h.owed
  fails d o hd := h.fails d o hd.1
  done d x hd := h.done d x hd.1

/-- **Restricting both sides**: coverage holds between the restrictions where every admitted
target entry related to an admitted source entry `P` selects is one `Q` selects. -/
theorem Covers.restrict {P : A.Entry → Prop} {Q : B.Entry → Prop} (h : Covers A B re ro support)
    (hPQ : ∀ d e, A.admitted d → P d → re d e → B.admitted e → Q e) :
    Covers (A.restrict P) (B.restrict Q) re ro support where
  entry d hd :=
    let ⟨e, he, hae⟩ := h.entry d hd.1
    ⟨e, he, hae, hPQ d e hd.1 hd.2 he hae⟩
  owed := h.owed
  fails d o hd ho hf :=
    let ⟨e, he, hae, o', hs, hfe⟩ := h.fails d o hd.1 ho hf
    ⟨e, he, ⟨hae, hPQ d e hd.1 hd.2 he hae⟩, o', hs, hfe⟩
  done d x hd hx :=
    let ⟨e, he, hae, hy⟩ := h.done d x hd.1 hx
    ⟨e, he, ⟨hae, hPQ d e hd.1 hd.2 he hae⟩, hy⟩

/-- **Restricting both sides keeps exactness where selected**, on the restricted entries. -/
theorem CoversExactWhere.restrict {P : A.Entry → Prop} {Q : B.Entry → Prop}
    {X : A.Entry → A.Out → Prop} (h : CoversExactWhere A B re ro support X)
    (hPQ : ∀ d e, A.admitted d → P d → re d e → B.admitted e → Q e) :
    CoversExactWhere (A.restrict P) (B.restrict Q) re ro support X where
  covers := h.covers.restrict hPQ
  done d x hd hx hX :=
    let ⟨e, he, hae, y, hy, hxy⟩ := h.done d x hd.1 hx hX
    ⟨e, he, ⟨hae, hPQ d e hd.1 hd.2 he hae⟩, y, hy, hxy⟩

/-- **Restricting both sides keeps exact coverage.** -/
theorem CoversExact.restrict {P : A.Entry → Prop} {Q : B.Entry → Prop}
    (h : CoversExact A B re ro support)
    (hPQ : ∀ d e, A.admitted d → P d → re d e → B.admitted e → Q e) :
    CoversExact (A.restrict P) (B.restrict Q) re ro support :=
  CoversExactWhere.exact_iff.mp ((h.toWhere (P := fun _ _ => True)).restrict hPQ)

/-! ### Fewer owed obligations -/

/-- **Trusting in the source** keeps coverage: the source owes fewer obligations. -/
theorem Covers.trusting_left (h : Covers A B re ro support) (t : A.Obl → Prop) :
    Covers (A.trusting t) B re ro support where
  entry := h.entry
  owed o o' ho := h.owed o o' ho.1
  fails d o hd ho := h.fails d o hd ho.1
  done := h.done

/-- **Trusting in the target**: coverage holds to the target owing all but `t` where no support
of an owed source obligation is trusted and every source completion is answered by a related
completion or by an untrusted owed failure. -/
theorem Covers.trusting_right {t : B.Obl → Prop} (h : Covers A B re ro support)
    (ht : ∀ o o', A.owed o → support o o' → ¬ t o')
    (hdone : ∀ d x, A.admitted d → A.done d x → ∃ e, re d e ∧ B.admitted e ∧
      ((∃ y, B.done e y ∧ ro x y) ∨ ∃ o', B.owed o' ∧ ¬ t o' ∧ B.fails e o')) :
    Covers A (B.trusting t) re ro support where
  entry := h.entry
  owed o o' ho hs := ⟨h.owed o o' ho hs, ht o o' ho hs⟩
  fails := h.fails
  done d x hd hx :=
    let ⟨e, he, hae, hy⟩ := hdone d x hd hx
    ⟨e, he, hae, hy.imp id fun ⟨o', ho', hnt, hf⟩ => ⟨o', ⟨ho', hnt⟩, hf⟩⟩

/-- **Exact coverage into a trusting target**, where no support of an owed source obligation is
trusted. -/
theorem CoversExact.trusting_right {t : B.Obl → Prop} (h : CoversExact A B re ro support)
    (ht : ∀ o o', A.owed o → support o o' → ¬ t o') :
    CoversExact A (B.trusting t) re ro support :=
  .of_covers (h.covers.trusting_right ht fun d x hd hx =>
      let ⟨e, he, hae, y, hy, hxy⟩ := h.done d x hd hx
      ⟨e, he, hae, .inl ⟨y, hy, hxy⟩⟩)
    h.done

/-! ### Watched obligations into a system without them -/

/-- The support of a watched source into a target without watched obligations: an obligation of
`A` by its own support, a watched one by `wsupport`. -/
def intoSupport {V : Type} (support : A.Obl → B.Obl → Prop) (wsupport : V → B.Obl → Prop) :
    A.Obl ⊕ V → B.Obl → Prop :=
  fun o o' => Sum.elim (support · o') (wsupport · o') o

/-- **Coverage from a watched source into a system without watched obligations**: every owed
watched obligation that fails from an admitted entry has an owed support, by `wsupport`, failing
from a related admitted entry. -/
theorem Covers.watch_into {V : Type} {vf : A.Entry → V → Prop} {vo : V → Prop}
    (h : Covers A B re ro support) (wsupport : V → B.Obl → Prop)
    (hown : ∀ v o', vo v → wsupport v o' → B.owed o')
    (hfails : ∀ d v, A.admitted d → vo v → vf d v →
      ∃ e, re d e ∧ B.admitted e ∧ ∃ o', wsupport v o' ∧ B.fails e o') :
    Covers (A.watch V vf vo) B re ro (intoSupport support wsupport) where
  entry := h.entry
  owed o o' ho hs := by
    cases o with
    | inl a => exact h.owed a o' ho hs
    | inr v => exact hown v o' ho hs
  fails d o hd ho hf := by
    cases o with
    | inl a => exact h.fails d a hd ho hf
    | inr v => exact hfails d v hd ho hf
  done := h.done

/-- **Exactness where selected, from a watched source** into a system without watched
obligations. -/
theorem CoversExactWhere.watch_into {V : Type} {vf : A.Entry → V → Prop} {vo : V → Prop}
    {X : A.Entry → A.Out → Prop} (h : CoversExactWhere A B re ro support X)
    (wsupport : V → B.Obl → Prop) (hown : ∀ v o', vo v → wsupport v o' → B.owed o')
    (hfails : ∀ d v, A.admitted d → vo v → vf d v →
      ∃ e, re d e ∧ B.admitted e ∧ ∃ o', wsupport v o' ∧ B.fails e o') :
    CoversExactWhere (A.watch V vf vo) B re ro (intoSupport support wsupport) X :=
  ⟨h.covers.watch_into wsupport hown hfails, h.done⟩

end

end

end Strata.Dyn.ContractSem
