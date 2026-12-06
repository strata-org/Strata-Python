/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import Lean.Elab.Tactic.Basic
public import StrataDyn.ContractSem
public import StrataDyn.Core.Admit.Heads
import all StrataDyn.Core.Vocab
import all StrataDyn.Base
import all StrataDyn.Env

set_option autoImplicit false

/-- `dyn_kernel_rfl` for a goal `∀ xs, a = b`: close it by `fun xs => Eq.refl a`, which only the
kernel checks, so that a run with symbolic values is evaluated as a closed one is. -/
syntax (name := kernelRflForall) "kernel_rfl_forall" : tactic

open Lean Elab Meta in
@[tactic kernelRflForall] public meta def evalKernelRflForall : Tactic.Tactic := fun _ =>
  Tactic.closeMainGoalUsing `kernel_rfl_forall fun ty _ => do
    let ty ← instantiateMVars ty
    if ty.hasMVar || ty.hasFVar || ty.hasLevelParam then
      throwError "kernel_rfl_forall: the goal is not closed:{indentExpr ty}"
    let pf ← forallTelescope ty fun xs body => do
      let .app (.app (.app (.const ``Eq us) α) a) _ := body
        | throwError "kernel_rfl_forall: not an equation under binders:{indentExpr body}"
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl us) α a)
    return mkConst (← Meta.mkAuxLemma [] ty pf)

/-!
# The contract semantics at a small interpretation

Pins of the contract semantics, at an interpretation of its own (`mini`): the base's unit,
Booleans and integers, and the rules of the base's `jump`, which `ret` is, and of the
vocabulary's `ge`, `assertProperty`, `assumeDowncast`, `forallInt` and `forallIntFree`.  Each pin
is named by the change to the semantics that makes it false (`catches_…`).

**A false assumption in a contract region makes the region undefined**, as a failure in it does:

* the blocking-requires toy, with a trailing `assert true` so that only the clause can fail: a
  `requires` clause that assumes `false` fails its caller at the call, where the whole program owes
  it (`catches_pruned_requires`);
* a strict universal whose body assumes `i >= 0` and returns `true` is undefined, since its body is
  at every negative index (`catches_strict_binder_ignoring_domain`), so a `requires` clause that is
  that universal fails its caller (`catches_pruned_binder`); the tolerant universal ignores the
  negative indices and is true (`catches_tolerant_binder_failing_domain`);
* a free `ensures` clause that assumes `false` assumes nothing: its caller goes on past the call to
  an `assert false` after it, which fails (`catches_assumed_free_clause`).

**Clauses, calls and the link** (`Pins`): a false checked `ensures` clause fails the exit, a false
`requires` clause fails the caller, a call read by contract completes with a reply the callee's
body cannot give, and the link's premises hold at a root, where `link_done` applies.
-/

namespace Strata.Dyn.ContractSemTest.Mini

open Exec ContractSem Core Ref

/-! ## The interpretation -/

/-- The carriers: `Unit`, `Bool` and `Int` at the heads of the base's types, nothing else. -/
def HM : Nat → List Type → Type
  | 2, [] => Unit
  | 3, [] => Bool
  | 4, [] => Int
  | _, _ => PEmpty

/-- An operation's meaning here, whose rule does not loop. -/
abbrev MOp : Type := Op (Ty.decode Run HM) Unit Empty

/-- A rule that takes no type arguments. -/
def plain (o : MOp) : List Ty → Option MOp
  | [] => some o
  | _ :: _ => none

/-- An assertion or an assumption. -/
def check (f : Bool → Tree (Ty.decode Run HM) Run Unit [] [] Empty Unit) : List Ty → Option MOp :=
  plain ⟨insnShape [tBool] tUnit, .machine (.sem f)⟩

/-- The universal over the integers of region `0`, strict or tolerant. -/
def forallRule (strict : Bool) : List Ty → Option MOp :=
  plain ⟨insnShape [] tBool [([tInt], tBool)],
    .own (.vis (.inr (.quant ⟨0, by decide⟩ strict)) .ret)⟩

/-- The rules, each with its operation's name. -/
noncomputable def rules : List (Name × (List Ty → Option MOp)) :=
  [ (Base.jump.name, plain ⟨⟨[], none, none, [[]], []⟩,
      .machine (.sem (BaseRules.jump ⟨fun _ => .exit (.here .nil)⟩))⟩),
    (Vocab.ge.name, plain ⟨insnShape [tInt, tInt] tBool, .machine (.pure VocabRules.ge)⟩),
    (Vocab.assertProperty.name, check VocabRules.assertProperty),
    (Vocab.assumeDowncast.name, check VocabRules.assumeDowncast),
    (Vocab.forallInt.name, forallRule true),
    (Vocab.forallIntFree.name, forallRule false) ]

/-- **The interpretation**: unit, Booleans and integers; no sets of locations; every world. -/
noncomputable def mini : ContractSem.Interp where
  H := HM
  W := Unit
  head := head
  index := indexIn rules
  St _ := Empty
  op key := (rules[key.1]?).bind (·.2 key.2.toList)
  unit := tUnit
  unitVal := ()
  bool := tBool
  ofBool := id
  asBool := id
  asBool_ofBool _ := rfl
  int := tInt
  ofInt := id
  float := tUnit
  ofFloat _ := ()
  str := tUnit
  ofStr _ := none
  fresh s l := s.cells l = none
  fresh_free _ _ h := h
  fresh_finite _ h := h.free
  freshCaps s j := j ≠ 0 ∧ s.caps j = none
  freshCaps_free _ _ h := h
  freshCaps_finite _ h := h.freeCaps
  Loc := Empty
  live _ := nofun
  same := nofun
  refs _ _ := nofun
  locTag := none
  parts _ _ _ := False
  havoc _ _ := True

/-! ## Modules

Modules over Core's vocabulary.  The base's type handles reach their raw expressions through
`Array.mapM`, which the kernel does not reduce, so the types are literal ones (`lit`), which stand
for the same raw expressions. -/

abbrev E : Env Unit := Core.Vocab.env

/-- The closed type `t`, as its raw expression `r`. -/
def lit {k : Kind} (t : TypeExpr E #[] k) (r : TypeExpr.Raw) (h : t.toRaw = r) : TypeExpr E #[] k :=
  TypeExpr.mk r ((show t.expr = r from h) ▸ t.wf)

attribute [local simp] Base.Unit Base.Internal.Unit.toRaw_ty Base.Int Base.Internal.Int.toRaw_ty
  Base.Bool Base.Internal.Bool.toRaw_ty Base.Internal.Fn.toRaw_ty TypeList.ofTypes

def tyUnit : TypeExpr E := lit Base.Unit (.app Base.Unit.name #[]) (by simp)
def tyBool : TypeExpr E := lit Base.Bool (.app Base.Bool.name #[]) (by simp)
def tyInt : TypeExpr E := lit Base.Int (.app Base.Int.name #[]) (by simp)
def tyFnInt : TypeExpr E :=
  lit (Base.Fn (TypeList.ofTypes #[]) Base.Int)
    (.app Base.Fn.name #[.list #[], .app Base.Int.name #[]]) (by simp)
def tlNil : TypeList E := lit (TypeList.ofTypes #[]) (.list #[]) (by simp)
def val (i : Nat) (t : TypeExpr E) : ValDecl E := ⟨⟨i⟩, t⟩
def lbl (s : String) : Label := ⟨.str .base s⟩

/-- The application of `r` to the values `args`, with no successor and no region. -/
def app {isig : InsnSig E} (d : ValDecl E) (r : InsnRef E isig) (ta : TypeArgs E isig.scope)
    (args : List Nat) : Instruction E Unit :=
  .apply () d r ta (args.map (⟨·⟩)).toArray #[] #[]

/-- The block `l` on the parameters `ps`: the instructions `is`, then `ret` of the value `x`. -/
def block (l : String) (ps : Array (ValDecl E)) (is : Array (Instruction E Unit)) (x : Nat) :
    Block E Unit :=
  { label := lbl l, params := ps, instrs := is, term := .ret () ⟨x⟩, info := () }

/-- `name() -> t`, with the contract `c`, defined with the body `b`, or extern. -/
def fn (name : String) (t : TypeExpr E) (b : Option (Block E Unit)) (c : Contract E Unit := {}) :
    Func E Unit where
  name := .str .base name
  params := #[]
  retType := t
  extern := b.isNone
  blocks := b.toArray
  contract := c
  names := #[]
  info := ()

/-- `z = n; ret z`. -/
def constBody (n : Int) : Block E Unit := block "entry" #[] #[.const () (val 0 tyInt) (.int n)] 0

/-- The first two instructions of a caller of `callee`: `f = @callee; r = callCode(f)`. -/
def callOf (callee : String) : Array (Instruction E Unit) :=
  #[.const () (val 0 tyFnInt) (.func (.str .base callee)),
    .apply () (val 1 tyInt) (Base.callCode.ref (e := E)) ⟨#[.list tlNil, .ty tyInt], rfl⟩ #[⟨0⟩]
      #[] #[]]

/-- `name() -> Int`: `f = @callee; r = callCode(f); ret r`. -/
def callerFn (name callee : String) : Func E Unit :=
  fn name tyInt (some (block "entry" #[] (callOf callee) 1))

/-- A clause on the parameters `ps` that assumes `false`, then returns `b`:
`f = false; d = assumeDowncast(f); r = b; ret r`. -/
def assumesFalse (ps : Array (ValDecl E)) (b : Bool) : Region E Unit :=
  ⟨#[block "clause" ps #[.const () (val 10 tyBool) (.bool false),
    app (val 11 tyUnit) (Vocab.assumeDowncast.ref (e := E)) ⟨#[], rfl⟩ [10],
    .const () (val 12 tyBool) (.bool b)] 12]⟩

/-- A universal's body: `body(i): z = 0; c = i >= z; d = assumeDowncast(c); t = true; ret t`. -/
def body : Region E Unit :=
  ⟨#[block "body" #[val 20 tyInt] #[.const () (val 21 tyInt) (.int 0),
    app (val 22 tyBool) (Vocab.ge.ref (e := E)) ⟨#[], rfl⟩ [20, 21],
    app (val 23 tyUnit) (Vocab.assumeDowncast.ref (e := E)) ⟨#[], rfl⟩ [22],
    .const () (val 24 tyBool) (.bool true)] 24]⟩

/-- The universal of `body` over `r`'s operation. -/
def quantOf {isig : InsnSig E} (r : InsnRef E isig) (ta : TypeArgs E isig.scope) :
    Instruction E Unit :=
  .apply () (val 10 tyBool) r ta #[] #[] #[body]

/-- A clause that is the universal of `body`, strict (`forallInt`) or tolerant (`forallIntFree`):
`b = forallInt(body); ret b`. -/
def binder (strict : Bool) : Region E Unit :=
  ⟨#[block "clause" #[] #[if strict then quantOf (Vocab.forallInt.ref (e := E)) ⟨#[], rfl⟩
    else quantOf (Vocab.forallIntFree.ref (e := E)) ⟨#[], rfl⟩] 10]⟩

/-! ## What the examples share -/

/-- The empty state. -/
noncomputable def s₀ : mini.S := { world := () }

/-- The empty state is sound. -/
theorem s₀_ok {M : Module.Raw E Unit} : StateOK mini M s₀ :=
  ⟨⟨0, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- A call of function `i` of `M`, of no parameters and the result tag `t`. -/
def inv {M : Module.Raw E Unit} (i : Nat) (h : i < M.funcs.size) (t : Ty)
    (hs : mini.sig (M.funcs[i]'h) = some ([], t)) : Invocation mini M :=
  ⟨i, h, [], t, hs, .nil⟩

/-- The point `n` of the entry block of `f`. -/
def site (f : String) (n : Nat) : Site := ⟨.str .base f, [], ⟨lbl "entry", n⟩⟩

/-- The call law that constrains nothing. -/
def law {M : Module.Raw E Unit} : Law mini M := fun _ _ _ _ => True

/-- No head invariant. -/
def noHeads : Heads := ⟨fun _ => False, fun _ => []⟩

/-- A call of no arguments from the empty state is admitted where its `requires` clauses hold. -/
theorem admitted {M : Module.Raw E Unit} {e : Entry mini M} (hs : e.state = s₀)
    (ha : e.call.args.toList = []) (hp : Pre mini M e.call e.state) : Admitted mini M e :=
  ⟨hp, ⟨fun _ h => (by rw [ha] at h; cases h), by rw [hs]; exact s₀_ok⟩⟩

/-- The whole program of `M` from the root `e`. -/
noncomputable abbrev wholeAt {M : Module.Raw E Unit} (e : Entry mini M) : Sys :=
  Whole mini M law noHeads (· = e.call.fn.name)

/-- A defined function called with no arguments from the empty state, where its `requires`
clauses hold, is an admitted root of the whole program from it. -/
theorem root_admitted {M : Module.Raw E Unit} {e : Entry mini M} (hs : e.state = s₀)
    (ha : e.call.args.toList = []) (hd : e.call.defined = true) (hp : Pre mini M e.call e.state) :
    (wholeAt e).admitted e :=
  ⟨rfl, hd, admitted hs ha hp⟩

/-- **The whole program owes the check at `p` from the root `e`, and it fails**: `e` is an admitted
root, the check is owed, and it fails in an activation `e` reaches. -/
def OwesFailure {M : Module.Raw E Unit} (e : Entry mini M) (p : Site) : Prop :=
  (wholeAt e).admitted e ∧ (wholeAt e).owed (.check p) ∧ (wholeAt e).fails e (.check p)

/-- An integer is valid in every state: nothing reachable from it is a handle. -/
theorem valid_int {M : Module.Raw E Unit} {s : mini.S} (n : Int) : Valid mini M s ⟨tInt, n⟩ := by
  intro w hw
  obtain rfl : w = ⟨tInt, n⟩ := by
    induction hw with
    | root h => exact List.mem_singleton.mp h
    | part _ hp _ => exact hp.elim
    | cell _ _ ih => cases ih
    | caps _ _ _ ih => cases ih
  trivial

/-- **A call of no arguments that returns an integer in the empty state keeps what every call
keeps.** -/
theorem lawful {M : Module.Raw E Unit} {c : Invocation mini M} (hr : c.ret = tInt)
    (ha : c.args.toList = []) (v : mini.I c.ret) : Lawful mini M law c s₀ v s₀ := by
  refine ⟨trivial, ⟨fun _ x h => ⟨x, h, rfl⟩, fun _ _ h => h⟩, fun _ => ⟨fun x hx => ?_, s₀_ok⟩⟩
  rw [ha, List.mem_singleton] at hx
  subst hx
  obtain ⟨t, h⟩ := c
  cases hr
  exact valid_int v

/-- A call whose only `requires` clause is `k` has `k`'s verdict at the call. -/
theorem preVerdict_one {M : Module.Raw E Unit} {c : Invocation mini M} {s : mini.S}
    {k : Clause E Unit} (h : c.fn.contract.requires.toList = [k]) :
    preVerdict mini (den mini M) c s =
      Verdict.ofChecked mini [(0, den mini M k.region ⟨c.vals, s, s, 0⟩ [])] := by
  simp only [preVerdict, h]
  rfl

/-- **A caller that reaches a call of `c` in two steps, where `c`'s `requires` clause `k` fails,
ends failed at the call, and nowhere else**, under every call reading. -/
theorem caller_fails {M : Module.Raw E Unit} {e : Entry mini M} {c : Invocation mini M} {k : Nat}
    {p : Site} (h₂ : e.detN 2 = some (.running (e.at 2)))
    (hc : (e.at 2).callee? (.fn e.call e.state) = some c)
    (hp : (e.at 2).site (.fn e.call e.state) = p)
    (hv : preVerdict mini (den mini M) c (e.at 2).now = .fails k) (C : Calls mini M) :
    Ends mini M C e (.failed [] p (.requires k)) ∧
      ∀ y, Ends mini M C e y → y = .failed [] p (.requires k) := by
  have hd := Conf.det_call_fails (D := den mini M) hc hv
  rw [hp] at hd
  unfold Entry.detN at h₂
  split at h₂
  · next a ha => exact Ends.only_of_detN 3 ⟨a, ha, Conf.detN_succ_of 2 h₂ hd⟩ C
  · cases h₂

/-- **A caller that reaches a call of `c` in two steps ends where it ends after the call**, from a
reply that the reading `C` gives. -/
theorem caller_ends {M : Module.Raw E Unit} {e : Entry mini M} {c : Invocation mini M}
    {C : Calls mini M} {v : mini.I c.ret} {s' : mini.S} {a' : Conf mini E Unit} {n : Nat}
    {x : Final mini} (h₂ : e.detN 2 = some (.running (e.at 2)))
    (hc : (e.at 2).nextCall? (den mini M) (.fn e.call e.state) = some c)
    (hC : C c (e.at 2).now (.ends (.done v s')))
    (hr : (e.at 2).resumeCall? ⟨c.ret, v⟩ s' = some a')
    (hend : a'.detN mini (den mini M) (.fn e.call e.state) n = some (.ended x)) :
    Ends mini M C e x := by
  obtain ⟨a₀, ha₀, hrun⟩ := Entry.reach_at (C := C) 2 h₂
  exact .inl ⟨a₀, ha₀, Run.trans (hrun.tail (Step.of_call_done hc hC hr)) (Run.of_detN n hend)⟩

/-! ## A false assumption in a contract region -/

/-- `name() -> Int`: `f = @callee; r = callCode(f); b = c; a = assertProperty(b); ret r`. -/
def assertingFn (name callee : String) (c : Bool) : Func E Unit :=
  fn name tyInt (some (block "entry" #[] (callOf callee ++ #[.const () (val 2 tyBool) (.bool c),
    app (val 3 tyUnit) (Vocab.assertProperty.ref (e := E)) ⟨#[], rfl⟩ [2]]) 1))

/-- **The blocking-requires toy**, with a trailing `assert true`: `main` calls `g`, whose
`requires` clause assumes `false` and returns `true`.  `c2` calls `p`, whose `requires`
clause is the strict universal of `body`.  `c4` calls the extern `q`, whose free `ensures` clause
assumes `false` and returns `false`, then asserts `false`. -/
def toy : Module.Raw E Unit := { name := .str .base "toy", info := (), funcs := #[
  assertingFn "main" "g" true,
  fn "g" tyInt (some (constBody 0)) { requires := #[{ region := assumesFalse #[] true }] },
  callerFn "c2" "p",
  fn "p" tyInt (some (constBody 0)) { requires := #[{ region := binder true }] },
  assertingFn "c4" "q" false,
  fn "q" tyInt none
    { ensures := #[{ region := assumesFalse #[val 9 tyInt] false, free := true }] }] }

noncomputable def mainE : Entry mini toy := ⟨inv 0 (by decide) tInt (by dyn_kernel_rfl), s₀⟩
def cG : Invocation mini toy := inv 1 (by decide) tInt (by dyn_kernel_rfl)
noncomputable def c2E : Entry mini toy := ⟨inv 2 (by decide) tInt (by dyn_kernel_rfl), s₀⟩
def cP : Invocation mini toy := inv 3 (by decide) tInt (by dyn_kernel_rfl)
noncomputable def c4E : Entry mini toy := ⟨inv 4 (by decide) tInt (by dyn_kernel_rfl), s₀⟩
def cQ : Invocation mini toy := inv 5 (by decide) tInt (by dyn_kernel_rfl)

/-- The site of the assumption in `assumesFalse`. -/
def assumeSite : Site := ⟨.base, [], ⟨lbl "clause", 1⟩⟩

/-- **`main` fails at the call of `g`, by `g`'s `requires` clause, and ends nowhere else**, under
every call reading: the clause is undefined, since its run blocks at the assumption. -/
theorem toy_main_ends (C : Calls mini toy) :
    Ends mini toy C mainE (.failed [] (site "main" 1) (.requires 0)) ∧
      ∀ y, Ends mini toy C mainE y → y = .failed [] (site "main" 1) (.requires 0) := by
  have hr : den mini toy (assumesFalse #[] true)
      ⟨cG.vals, (mainE.at 2).now, (mainE.at 2).now, 0⟩ [] = .undefined :=
    Region.den_blocked_of_run (n := 5) (q := assumeSite) (by dyn_kernel_rfl)
  exact caller_fails (c := cG) (by dyn_kernel_rfl) (by dyn_kernel_rfl) (by dyn_kernel_rfl)
    (by rw [preVerdict_one rfl, hr]; rfl) C

/-- **Catches a blocking `requires` clause read as pruned**, which stops the caller at the call
with nothing owed: in the blocking-requires toy the whole program owes `main`'s failure at the
call. -/
theorem catches_pruned_requires : OwesFailure mainE (site "main" 1) :=
  ⟨root_admitted rfl rfl (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    mainE, [], .root, .inl ⟨_, (toy_main_ends _).1⟩⟩

/-- The context of `p`'s `requires` clause at a call from the empty state. -/
noncomputable def pCtx : ContractSem.Ctx (Dyn mini.I) mini.S := ⟨cP.vals, s₀, s₀, 0⟩

/-- The run of `binder strict` in `pCtx`, at its start and at its binder, one step in. -/
noncomputable def bStart (strict : Bool) : Conf mini E Unit :=
  (Conf.region? (binder strict) pCtx []).getD (Conf.idle s₀)
noncomputable def bAt (strict : Bool) : Conf mini E Unit :=
  (bStart strict).after (Region.nestedDen mini toy (binder strict)) (Root.spec : Root mini toy) 1

/-- What the body sees at the binder. -/
noncomputable def bodyCtx : ContractSem.Ctx (Dyn mini.I) mini.S := (bAt true).binderCtx

/-- At a nonnegative index the body returns `true`. -/
theorem body_nonneg : ∀ n : Nat,
    Region.detN mini toy body bodyCtx [⟨mini.int, mini.ofInt (Int.ofNat n)⟩] 10 =
      some (.ended (.done ⟨tBool, true⟩ s₀)) := by
  kernel_rfl_forall

/-- At a negative index the body's run blocks at the assumption. -/
theorem body_neg : ∀ n : Nat,
    Region.detN mini toy body bodyCtx [⟨mini.int, mini.ofInt (Int.negSucc n)⟩] 10 =
      some (.ended (.blocked ⟨.base, [], ⟨lbl "body", 2⟩⟩)) := by
  kernel_rfl_forall

/-- **The body at every index** is true where the index is nonnegative and undefined where it is
negative. -/
theorem body_cases (i : IndexSort.int.Vals mini) :
    SpecVal.bool mini (den mini toy body bodyCtx [⟨mini.int, mini.ofInt i⟩]) = .value true ∨
      SpecVal.bool mini (den mini toy body bodyCtx [⟨mini.int, mini.ofInt i⟩]) = .undefined := by
  cases i with
  | ofNat n => left; simp only [den]; rw [Region.den_of_run (body_nonneg n)]; rfl
  | negSucc n => right; simp only [den]; rw [Region.den_blocked_of_run (body_neg n)]; rfl

/-- The body is unsupported at no index. -/
theorem body_supported (i : IndexSort.int.Vals mini) (w : Why) :
    SpecVal.bool mini (den mini toy body bodyCtx [⟨mini.int, mini.ofInt i⟩]) ≠ .unsupported w := by
  rcases body_cases i with h | h <;> rw [h] <;> nofun

/-- The body at the binder of `binder strict`, at every index: nested in the binder's clause. -/
theorem body_at (strict : Bool) :
    (fun x : IndexSort.int.Vals mini =>
        Region.nestedDen mini toy (binder strict) body (bAt strict).binderCtx
          [IndexSort.int.val mini x]) =
      fun i : IndexSort.int.Vals mini => den mini toy body bodyCtx [⟨mini.int, mini.ofInt i⟩] := by
  have hd : Region.depth body < Region.depth (binder strict) := by cases strict <;> decide
  have hc : (bAt strict).binderCtx = bodyCtx := by cases strict <;> dyn_kernel_rfl
  funext i
  simp only [Region.nestedDen, hd, ↓reduceDIte, hc]

/-- **Catches a strict universal that ignores where its body is undefined, or is pruned by it**:
the strict universal of `body`, which is undefined at every negative index and true elsewhere, is
undefined, not true and not pruned. -/
theorem catches_strict_binder_ignoring_domain :
    den mini toy (binder true) pCtx [] = .undefined := by
  have hq : quantVal mini true (fun x : IndexSort.int.Vals mini =>
      Region.nestedDen mini toy (binder true) body (bAt true).binderCtx
        [IndexSort.int.val mini x]) = .undefined := by
    rw [body_at]
    exact quantVal_strict_undefined ⟨Int.negSucc 0, Region.den_blocked_of_run (body_neg 0)⟩
      body_supported
  have hd := Conf.det_quant_undefined (root := (Root.spec : Root mini toy))
    (by dyn_kernel_rfl : (bAt true).quant? = some (body, true, .int)) hq
  exact Region.den_failed_of_detN (a := bStart true) (by dyn_kernel_rfl)
    (Conf.detN_succ_of 1 (a' := bAt true) (by dyn_kernel_rfl) hd)

/-- **Catches a strict universal pruned by a blocking index**, which stops its caller with nothing
owed, **or ignoring it**, which lets the call go on: the whole program owes `c2`'s failure at the
call of `p`, by `p`'s `requires` clause. -/
theorem catches_pruned_binder : OwesFailure c2E (site "c2" 1) := by
  have hnow : (c2E.at 2).now = s₀ := by dyn_kernel_rfl
  have hv : preVerdict mini (den mini toy) cP (c2E.at 2).now = .fails 0 := by
    rw [preVerdict_one rfl, hnow]
    change Verdict.ofChecked mini [(0, den mini toy (binder true) pCtx [])] = _
    rw [catches_strict_binder_ignoring_domain]
    rfl
  exact ⟨root_admitted rfl rfl (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    c2E, [], .root, .inl ⟨_, (caller_fails (by dyn_kernel_rfl) (by dyn_kernel_rfl)
      (by dyn_kernel_rfl) hv _).1⟩⟩

/-- **Catches a tolerant universal that fails where its body is undefined**, or reads it as false:
the tolerant universal of `body` ignores the negative indices and is true. -/
theorem catches_tolerant_binder_failing_domain :
    den mini toy (binder false) pCtx [] = .value ⟨tBool, true⟩ := by
  have hq : quantVal mini false (fun x : IndexSort.int.Vals mini =>
      Region.nestedDen mini toy (binder false) body (bAt false).binderCtx
        [IndexSort.int.val mini x]) = .value true := by
    rw [body_at, quantVal_tolerant body_supported]
    simp only [SpecVal.value.injEq, decide_eq_true_iff, not_exists]
    intro i
    rcases body_cases i with h | h <;> rw [h] <;> nofun
  have hd := Conf.det_quant_value (root := (Root.spec : Root mini toy))
    (by dyn_kernel_rfl : (bAt false).quant? = some (body, false, .int)) hq
    (a' := ((bAt false).resumeQuant? true).getD (bAt false)) (by dyn_kernel_rfl)
  exact Region.den_of_detN (a := bStart false) (by dyn_kernel_rfl)
    (Conf.detN_trans 2 (Conf.detN_succ_of 1 (a' := bAt false) (by dyn_kernel_rfl) hd)
      (by dyn_kernel_rfl : (((bAt false).resumeQuant? true).getD (bAt false)).detN mini
        (Region.nestedDen mini toy (binder false)) (Root.spec : Root mini toy) 3 =
          some (.ended (.done ⟨tBool, true⟩ s₀))))

/-- **`q`'s free `ensures` clause assumes nothing**: at the reply `99` its run blocks, so it is
undefined there, and the reply is allowed. -/
theorem free_allowed : Allowed mini toy law cQ s₀ (99 : Int) s₀ := by
  have hframe : frameOf mini (den mini toy) cQ s₀ = .none := by dyn_kernel_rfl
  refine ⟨fun k hk => ?_, by unfold FrameOk; rw [hframe]; trivial, lawful rfl rfl _⟩
  obtain rfl : k = { region := assumesFalse #[val 9 tyInt] false, free := true } :=
    List.mem_singleton.mp hk
  exact .inl (Region.den_blocked_of_run (n := 5) (q := assumeSite) (by dyn_kernel_rfl))

/-- The failure of `assertProperty` on `false`. -/
def assertFails : Cause :=
  .fault (.failure s!"core.assert: false condition ({AssertKind.property.word})")

/-- **Catches a blocking free clause read as assumed**, which allows no reply, so that its caller
stops at the call and what follows holds vacuously: the whole program owes `c4`'s `assert false`
after the call of `q`. -/
theorem catches_assumed_free_clause : OwesFailure c4E (site "c4" 3) := by
  refine ⟨root_admitted rfl rfl (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    c4E, [], .root, .inl ⟨assertFails, ?_⟩⟩
  have hnow : (c4E.at 2).now = s₀ := by dyn_kernel_rfl
  refine caller_ends (c := cQ) (v := (99 : Int)) (s' := s₀) (n := 5)
    (a' := ((c4E.at 2).resumeCall? ⟨cQ.ret, (99 : Int)⟩ s₀).getD (c4E.at 2))
    (by dyn_kernel_rfl) (by dyn_kernel_rfl) ?_ (by dyn_kernel_rfl) (by dyn_kernel_rfl)
  rw [hnow, callsBy_opaque (by dyn_kernel_rfl)]
  exact free_allowed

/-! ## Clauses, calls and the link

The cases the contract semantics' meaning rests on, at a module of its own: a checked `ensures`
clause that is false fails the exit (`catches_unchecked_ensures`); a `requires` clause that is
false fails the caller at the call (`catches_ignored_requires`); a call read by contract completes
with a reply its callee's body cannot give (`catches_body_only_calls`); and the link's premises
hold at a root, where `link_done` moves the whole program's completion to the modular reading
(`catches_vacuous_link`).  An empty admission falsifies the first three; an empty set of owed checks or of
failures falsifies the first two, and an empty set of ends the last two. -/

namespace Pins

/-- A clause on the parameters `ps` that returns `b`. -/
def retClause (ps : Array (ValDecl E)) (b : Bool) : Region E Unit :=
  ⟨#[block "clause" ps #[.const () (val 10 tyBool) (.bool b)] 10]⟩

/-- `main` calls `k`, which returns `7`; `bad` returns `0` and ensures `false`; `c2` calls `p`,
which requires `false`. -/
def M : Module.Raw E Unit := { name := .str .base "pins", info := (), funcs := #[
  callerFn "main" "k",
  fn "k" tyInt (some (constBody 7)),
  fn "bad" tyInt (some (constBody 0)) { ensures := #[{ region := retClause #[val 9 tyInt] false }] },
  fn "p" tyInt (some (constBody 0)) { requires := #[{ region := retClause #[] false }] },
  callerFn "c2" "p"] }

noncomputable def mainE : Entry mini M := ⟨inv 0 (by decide) tInt (by dyn_kernel_rfl), s₀⟩
def cK : Invocation mini M := inv 1 (by decide) tInt (by dyn_kernel_rfl)
noncomputable def badE : Entry mini M := ⟨inv 2 (by decide) tInt (by dyn_kernel_rfl), s₀⟩
def cP : Invocation mini M := inv 3 (by decide) tInt (by dyn_kernel_rfl)
noncomputable def c2E : Entry mini M := ⟨inv 4 (by decide) tInt (by dyn_kernel_rfl), s₀⟩

/-- **`bad` fails at its exit, by its `ensures` clause, and ends nowhere else**, under every call
reading. -/
theorem bad_ends (C : Calls mini M) :
    Ends mini M C badE (.failed [] (site "bad" 1) (.ensures 0)) ∧
      ∀ y, Ends mini M C badE y → y = .failed [] (site "bad" 1) (.ensures 0) := by
  have hf : den mini M (retClause #[val 9 tyInt] false) ⟨badE.call.vals, s₀, s₀, 0⟩
      [⟨tInt, (0 : Int)⟩] = .value ⟨tBool, false⟩ :=
    Region.den_of_run (n := 5) (s' := s₀) (by dyn_kernel_rfl)
  have hp : postVerdict mini (den mini M) badE.call s₀ s₀ ⟨tInt, (0 : Int)⟩ =
      Verdict.ofChecked mini [(0, den mini M (retClause #[val 9 tyInt] false)
        ⟨badE.call.vals, s₀, s₀, 0⟩ [⟨tInt, (0 : Int)⟩])] := by
    dyn_kernel_rfl
  have hv : postVerdict mini (den mini M) badE.call s₀ s₀ ⟨tInt, (0 : Int)⟩ = .fails 0 := by
    rw [hp, hf]; rfl
  have hx : exitEnd mini (den mini M) badE.call s₀ s₀ (site "bad" 1) ⟨tInt, (0 : Int)⟩ =
      .failed [] (site "bad" 1) (.ensures 0) := by
    simp only [exitEnd, show tInt = badE.call.ret from rfl, ne_eq, not_true_eq_false, ↓reduceIte, hv]
  have h : badE.detN 10 = some (.ended (exitEnd mini (den mini M) badE.call s₀ s₀ (site "bad" 1)
      ⟨tInt, (0 : Int)⟩)) := by
    dyn_kernel_rfl
  rw [hx] at h
  exact Entry.ends_only 10 h C

/-- **Catches an exit that does not check its `ensures` clauses**, a verdict that accepts a false
clause, a `requires` clause read in its place, and an empty admission, set of ends or set of
failures: the whole program owes `bad`'s failure at its exit. -/
theorem catches_unchecked_ensures : OwesFailure badE (site "bad" 1) :=
  ⟨root_admitted rfl rfl (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    badE, [], .root, .inl ⟨_, (bad_ends _).1⟩⟩

/-- **Catches a call that does not check its callee's `requires` clauses**, an `ensures` clause
read in their place, and a failure blamed elsewhere: the whole program owes `c2`'s failure at the
call of `p`. -/
theorem catches_ignored_requires : OwesFailure c2E (site "c2" 1) := by
  have hf : den mini M (retClause #[] false) ⟨cP.vals, (c2E.at 2).now, (c2E.at 2).now, 0⟩ [] =
      .value ⟨tBool, false⟩ :=
    Region.den_of_run (n := 5) (s' := (c2E.at 2).now) (by dyn_kernel_rfl)
  have hv : preVerdict mini (den mini M) cP (c2E.at 2).now = .fails 0 := by
    rw [preVerdict_one rfl, hf]; rfl
  exact ⟨root_admitted rfl rfl (by dyn_kernel_rfl) (by unfold Pre; dyn_kernel_rfl), trivial,
    c2E, [], .root, .inl ⟨_, (caller_fails (by dyn_kernel_rfl) (by dyn_kernel_rfl)
      (by dyn_kernel_rfl) hv _).1⟩⟩

/-- The transparent set of no function. -/
def noneT : Name → Bool := fun _ => false

/-- After two steps `main` calls `k`. -/
theorem main_calls : (mainE.at 2).nextCall? (den mini M) (.fn mainE.call mainE.state) = some cK := by
  dyn_kernel_rfl

/-- `main` calls `k` in the empty state. -/
theorem at2_now : (mainE.at 2).now = s₀ := by dyn_kernel_rfl

/-- Where `main` resumes after the reply `n` to its call of `k`, in the empty state. -/
noncomputable def resumed (n : Int) : Conf mini E Unit :=
  ((mainE.at 2).resumeCall? ⟨cK.ret, n⟩ s₀).getD (mainE.at 2)

/-- **`main` completes with the reply `n` to its call of `k`**, where the reading gives it. -/
theorem main_ends {C : Calls mini M} {n : Int} (h : C cK s₀ (.ends (.done n s₀)))
    (hr : (mainE.at 2).resumeCall? ⟨cK.ret, n⟩ s₀ = some (resumed n))
    (he : (resumed n).detN mini (den mini M) (.fn mainE.call mainE.state) 5 =
      some (.ended (.done ⟨tInt, n⟩ s₀))) :
    Ends mini M C mainE (.done ⟨tInt, n⟩ s₀) :=
  caller_ends (by dyn_kernel_rfl) main_calls (by rw [at2_now]; exact h) hr he

/-- **Catches a call read by its callee's body where it is to be read by contract**, an empty
`Allowed`, and an empty admission or set of ends of the modular reading: read by contract, `main`
completes with `99`, which `k`'s body, returning `7`, cannot give (`k_body_not_99`). -/
theorem catches_body_only_calls :
    (Modular mini M law noHeads noneT).admitted mainE ∧
      (Modular mini M law noHeads noneT).done mainE (⟨tInt, (99 : Int)⟩, s₀) := by
  have hframe : frameOf mini (den mini M) cK s₀ = .none := by dyn_kernel_rfl
  refine ⟨⟨⟨by dyn_kernel_rfl, rfl⟩, admitted rfl rfl (by unfold Pre; dyn_kernel_rfl)⟩,
    main_ends ?_ (by dyn_kernel_rfl) (by dyn_kernel_rfl)⟩
  rw [callsBy_opaque (by dyn_kernel_rfl)]
  exact ⟨fun _ h => (by cases h), by unfold FrameOk; rw [hframe]; trivial, lawful rfl rfl _⟩

/-- `k`'s activation from the state at the call. -/
noncomputable def kE : Entry mini M := ⟨cK, s₀⟩

/-- Read by body, `k` returns `7` in the empty state. -/
theorem k_ends : kE.detN 5 = some (.ended (.done ⟨tInt, (7 : Int)⟩ s₀)) := by dyn_kernel_rfl

/-- Read by body, `k` replies `7` in the empty state. -/
theorem k_body {v : mini.I cK.ret} {s' : mini.S}
    (h : callsBy mini M law allFns cK s₀ (.ends (.done v s'))) : v = (7 : Int) ∧ s' = s₀ := by
  rw [callsBy_transparent (by dyn_kernel_rfl)] at h
  have he := (Entry.ends_only (e := kE) 5 k_ends (callsBy mini M law allFns)).2 _ h
  simp only [End.map, End.done.injEq] at he
  exact ⟨eq_of_heq (Sigma.mk.inj he.1).2, he.2⟩

/-- Read by body, `k` cannot reply `99`. -/
theorem k_body_not_99 : ¬ callsBy mini M law allFns cK s₀ (.ends (.done (99 : Int) s₀)) :=
  fun h => by
    have h7 : (99 : Int) = 7 := (k_body h).1
    exact absurd h7 (by decide)

/-- `k` makes no call. -/
theorem k_no_call {C : Calls mini M} {a₀ a : Conf mini E Unit} {c : Invocation mini M}
    (ha : Conf.start? kE.call kE.state = some a₀)
    (hr : Run mini M (den mini M) C (.fn kE.call kE.state) a₀ (.running a)) :
    ¬ a.Calling mini M (den mini M) (.fn kE.call kE.state) c := by
  have h := k_ends
  simp only [Entry.detN, ha] at h
  exact Run.not_calling_of_detN 5 h hr

/-- Read by body, `main` calls only `k`, from the empty state. -/
theorem main_calls_only {a₀ a : Conf mini E Unit} {c : Invocation mini M}
    (ha : Conf.start? mainE.call mainE.state = some a₀)
    (hr : Run mini M (den mini M) (callsBy mini M law allFns) (.fn mainE.call mainE.state) a₀
      (.running a))
    (hc : a.Calling mini M (den mini M) (.fn mainE.call mainE.state) c) : c = cK ∧ a.now = s₀ := by
  have h : mainE.detN 2 = some (.running (mainE.at 2)) := by dyn_kernel_rfl
  simp only [Entry.detN, ha] at h
  rcases Run.call_inv_running main_calls (Run.calling_after_detN 2 h hr hc) with
    rfl | ⟨v, s', b, hb, he, hr'⟩
  · exact ⟨Option.some.inj (hc.nextCall?.symm.trans main_calls), at2_now⟩
  · rw [at2_now] at hb
    obtain ⟨rfl, rfl⟩ := k_body hb
    have hres : (mainE.at 2).resumeCall? ⟨cK.ret, (7 : Int)⟩ s₀ = some (resumed 7) := by
      dyn_kernel_rfl
    rw [hres] at he
    cases he
    exact (Run.not_calling_of_detN 5 (e := .done ⟨tInt, (7 : Int)⟩ s₀) (by dyn_kernel_rfl) hr'
      hc).elim

/-- Read by body, the only call `main` makes, directly or through its callees, is of `k`, from the
empty state. -/
theorem main_makes {c : Invocation mini M} {s : mini.S}
    (hm : Makes mini M (callsBy mini M law allFns) allFns mainE c s) : c = cK ∧ s = s₀ := by
  obtain ⟨e, via, a₀, a, hreach, ha, hr, hc, rfl⟩ := hm
  have he : e = mainE ∨ e = kE := by
    clear hc hr ha
    induction hreach with
    | root => exact .inl rfl
    | call _ hs hr hc _ ih =>
      rcases ih with rfl | rfl
      · obtain ⟨rfl, hn⟩ := main_calls_only hs hr hc
        exact .inr (by rw [hn]; rfl)
      · exact (k_no_call hs hr hc).elim
  rcases he with rfl | rfl
  · exact main_calls_only ha hr hc
  · exact (k_no_call ha hr hc).elim

/-- **The link's premises hold at `main`**, from the transparent set of every function to that of
none. -/
theorem link : LinkPremises mini M law noneT allFns mainE where
  sub _ h := by cases h
  checked f hf _ k hk := by
    have h : M.funcs.toList.all (fun f => f.contract.ensures.toList.all fun k => !k.free) = true :=
      by dyn_kernel_rfl
    simpa using List.all_eq_true.mp (List.all_eq_true.mp h f (Array.mem_toList_iff.mpr hf)) k hk
  lawful c st hm _ _ v st' hb := by
    obtain ⟨rfl, rfl⟩ := main_makes hm
    have he := (Entry.ends_only (e := kE) 5 k_ends (callsBy mini M law allFns)).2 _ hb
    obtain rfl : st' = s₀ := (End.done.inj he).2
    exact lawful rfl rfl v
  entry c st hm _ _ := by
    obtain ⟨rfl, rfl⟩ := main_makes hm
    exact (admitted (e := kE) rfl rfl (by unfold Pre; dyn_kernel_rfl)).sound

/-- **Catches link premises that no root meets**: they hold at `main`, and `link_done` moves the
whole program's completion of `main` with `7` to the modular reading. -/
theorem catches_vacuous_link :
    LinkPremises mini M law noneT allFns mainE ∧
      (Modular mini M law noHeads noneT).done mainE (⟨tInt, (7 : Int)⟩, s₀) := by
  refine ⟨link, link_done link (main_ends ?_ (by dyn_kernel_rfl) (by dyn_kernel_rfl))⟩
  rw [callsBy_transparent (by dyn_kernel_rfl)]
  exact Entry.ends_of_detN (e := kE) 5 k_ends

end Pins

/-! ## Axioms: Lean's three only -/

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.catches_pruned_requires'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms catches_pruned_requires

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.catches_strict_binder_ignoring_domain'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms catches_strict_binder_ignoring_domain

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.catches_pruned_binder'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms catches_pruned_binder

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.catches_tolerant_binder_failing_domain'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms catches_tolerant_binder_failing_domain

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.catches_assumed_free_clause'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms catches_assumed_free_clause

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.Pins.catches_unchecked_ensures'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Pins.catches_unchecked_ensures

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.Pins.catches_ignored_requires'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Pins.catches_ignored_requires

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.Pins.catches_body_only_calls'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Pins.catches_body_only_calls

/--
info: '_private.StrataDynTest.ContractSem.MiniTest.0.Strata.Dyn.ContractSemTest.Mini.Pins.catches_vacuous_link'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Pins.catches_vacuous_link

end Strata.Dyn.ContractSemTest.Mini
