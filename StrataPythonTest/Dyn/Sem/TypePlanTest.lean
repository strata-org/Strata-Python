/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.TypePlanCorrect
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Sem.TypePlanCorrect

set_option autoImplicit false

/-!
# The plans of the calls of built-in types

`Proto.typeCallPlanned` admits the built-in types whose call makes no request before its
`__new__`; the rule monad's record (`pyTypePlan`) then gives the call's plan from its tables:
`Proto.newPlanOf` of the callee and `Proto.initPlanOf` of the result's class.  The fast path is
proved equal to the general one (`TypePlanCorrect.lean`); these tests pin that the record answers,
so that the fast path runs, what its tables hold, and that the law of `PyCalls.typePlan?`
(`PlanLaw`) rejects a plan that is not a planned type's own.
-/

namespace StrataPython.Dyn.Sem.TypePlanTest

open StrataPython.Dyn.Sem Proto

-- The guard holds for built-in types whose type is `type`, and not for `type`, whose call with
-- one argument is `type(x)`, nor for `super`, whose direct call checks its arguments first, nor for
-- a built-in function.
#guard typeCallPlanned .str
#guard typeCallPlanned .ValueError
#guard typeCallPlanned .KeyError
#guard !typeCallPlanned .type
#guard !typeCallPlanned .super
#guard !typeCallPlanned .len

-- The record answers for those, from its tables, and for no other value.
#guard (pyTypePlan (.builtin .str)).map (·.1) == some (.builtin .str)
#guard (pyTypePlan (.builtin .ValueError)).map (·.1) == some (.builtin .ValueError)
#guard (pyTypePlan (.builtin .KeyError)).map (·.1) == some (.builtin .LookupError)
#guard (pyTypePlan (.builtin .ExceptionGroup)).map (·.1) == some (.builtin .BaseExceptionGroup)
#guard (pyTypePlan (.builtin .list_iterator)).map (·.1) == some (.gap tpNewMismatchGap)
#guard (pyTypePlan (.builtin .type)).isNone
#guard (pyTypePlan (.builtin .super)).isNone
#guard (pyTypePlan (.builtin .len)).isNone
#guard (pyTypePlan (.obj 0)).isNone
#guard (pyTypePlan (.str (.ofString "str"))).isNone

-- `__new__`: a type's own `tp_new` (`str`, `ValueError`), its base's when the two share their C
-- function (`KeyError`'s is `LookupError`'s, `ExceptionGroup`'s is `BaseExceptionGroup`'s), and
-- the gap of a type whose `__new__` is `object`'s but whose `tp_new` is not (`list_iterator`).
#guard newPlanOf .str == .builtin .str
#guard newPlanOf .ValueError == .builtin .ValueError
#guard newPlanOf .KeyError == .builtin .LookupError
#guard newPlanOf .ExceptionGroup == .builtin .BaseExceptionGroup
#guard newPlanOf .list_iterator == .gap tpNewMismatchGap

-- `__init__` on a result's class: the class's own (`FileNotFoundError`, the class of
-- `OSError(2, "x")`), or `object`'s (`list_reverseiterator`, the class of `reversed([])`).
#guard initPlanOf Imm.toValue .FileNotFoundError ==
  .entry (.descr .FileNotFoundError "__init__" .slotWrapper)
#guard initPlanOf Imm.toValue .list_reverseiterator == .entry (.descr .object "__init__" .slotWrapper)
-- A Python-function `__init__`, which the model doesn't hold, and a class that is not a type.
#guard initPlanOf Imm.toValue .«_sitebuiltins.Quitter» ==
  .gap "the attribute Quitter.__init__ is not modelled yet"
#guard initPlanOf Imm.toValue .len == .gap "a lookup on a type that is not a class"

-- The law of `PyCalls.typePlan?` rejects a plan for a type that `typeCallPlanned` doesn't admit
-- (`len`), and a plan for an admitted type (`str`) that is not that type's.
example : ¬ PlanLaw Imm.toValue fun v => match v with
    | .builtin .len => some (newPlanOf .len, initPlanOf Imm.toValue)
    | _ => none := by
  intro h
  obtain ⟨b, hv, hb, -⟩ := h (.builtin .len) _ rfl
  cases hv
  exact absurd hb (by decide)

example : ¬ PlanLaw Imm.toValue fun v => match v with
    | .builtin .str => some (.gap "x", initPlanOf Imm.toValue)
    | _ => none := by
  intro h
  obtain ⟨b, hv, -, hp⟩ := h (.builtin .str) _ rfl
  cases hv
  exact absurd (congrArg Prod.fst hp) (by decide)

section
open Strata.Dyn.Exec
variable {σ : Type} [Store σ] [Decode σ]

-- The theorems that the dispatchers are their general definitions cover the records that run:
-- their reads are the rule monad's, so `hR` holds by `rfl`.
example {fr : Bool} (n : Nat) (viaMeta : Bool) (cls args kwargs : Value) :=
  typeCallN_eq (σ := σ) (inferInstance : PyWrites (PyM σ .writes fr) Value).toPyCalls rfl n viaMeta
    cls args kwargs
example {fr : Bool} (n : Nat) (viaMeta : Bool) (cls args kwargs : Value) :=
  typeCallN_eq (σ := σ) (inferInstance : PyCalls (PyM σ .calls fr) Value) rfl n viaMeta cls args
    kwargs
example (cls args kwargs : Value) :=
  typeCallStep_eq (σ := σ) (S := PyLoopState Value) inferInstance rfl cls args kwargs
example (cls obj args kwargs : Value) :=
  typeInitStep_eq (σ := σ) (S := PyLoopState Value) inferInstance rfl cls obj args kwargs

end

end StrataPython.Dyn.Sem.TypePlanTest
