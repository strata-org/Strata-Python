/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF
public import StrataPython.Dyn.Env
import StrataDyn.Env.WF
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Env
meta import StrataDyn.Env.WF
meta import StrataDyn.WF

set_option autoImplicit false

/-!
# Python functions, written as IR

Functions over `Py.env` written directly as blocks and checked by `Dyn.WF`: a literal
boxed into a Python value, a raising operation whose failure goes to a handler, a `truthy`
feeding a `branch`, a function returning `Except py.Value py.Value`, variadic operations,
and a completion dispatch.  Ill-formed variants check what the checker rejects.
-/

namespace StrataPython.Dyn.PyEnvTest

open Strata.Dyn

private def wf (fn : Func Py.env Unit) : Bool := decide fn.WF

private def illFormed (fn : Func Py.env Unit) : Bool := !decide fn.WF

/-- The value `%n`, of type `t`. -/
private def d (n : Nat) (t : TypeExpr Py.env) : ValDecl Py.env := ⟨⟨n⟩, t⟩

/-- The block called `s`. -/
private def lbl (s : String) : Label := ⟨.str .base s⟩

/-- A transfer to `s`, binding nothing. -/
private def to (s : String) : Target.Raw := ⟨lbl s, #[]⟩

/-- `%n = ok[Value, Value] %v`: a success, which a translated function returns. -/
private def mkOk (n v : Nat) : Instruction Py.env Unit :=
  .apply () (d n Py.failing) Base.Except.ok.ref ⟨#[.ty Py.Value, .ty Py.Value], rfl⟩
    #[⟨v⟩] #[] #[]

/-- `%n = error[Value, Value] %v`: a failure, which a translated function returns. -/
private def mkError (n v : Nat) : Instruction Py.env Unit :=
  .apply () (d n Py.failing) Base.Except.error.ref ⟨#[.ty Py.Value, .ty Py.Value], rfl⟩
    #[⟨v⟩] #[] #[]

/-! ## `def f(x): return x + 1`

    f(%0 : Value) : Except Value Value
      entry:
        %1 = const int 1
        %2 = py.intLit %1
        %3 = py.add %0 %2 ^propagate()    -- %3 : Value
        %4 = ok[Value, Value] %3
        ret %4
      propagate(%5 : Value):
        %6 = error[Value, Value] %5
        ret %6

`add`'s `err` successor is the handler, which receives the exception; the fall-through
result is the sum.  The function returns `Except Value Value`, so returning is `ok` and
propagating is `error`. -/

/-- `%2 = py.intLit %1`: the constant, boxed. -/
private def box : Instruction Py.env Unit :=
  .apply () (d 2 Py.Value) Py.intLit.ref ⟨#[], rfl⟩ #[⟨1⟩] #[] #[]

/-- `%3 = r args ^ks`, of type `t`. -/
private def op3 {isig : InsnSig Py.env} (r : InsnRef Py.env isig)
    (typeArgs : TypeArgs Py.env isig.scope) (args : Array Nat)
    (ks : Array Target.Raw := #[to "propagate"]) (t : TypeExpr Py.env := Py.Value) :
    Instruction Py.env Unit :=
  .apply () (d 3 t) r typeArgs (args.map (⟨·⟩)) ks #[]

/-- The handler at `%n`: it takes the exception and returns it as a failure. -/
private def propagateAt (n : Nat) : Block Py.env Unit :=
  { label := lbl "propagate", params := #[d n Py.Value], instrs := #[mkError (n + 1) n]
    term := .ret () ⟨n + 1⟩, info := () }

/-- `f`, with `%1 = const int 1`, then `box` and `op` given, then `ok`: each variant below
changes one of them. -/
private def fWith (box op : Instruction Py.env Unit) (ok : Instruction Py.env Unit := mkOk 4 3) :
    Func Py.env Unit where
  name    := Py.pn "f"
  params  := #[d 0 Py.Value]
  retType := Py.failing
  blocks  := #[{ label := lbl "entry", params := #[d 0 Py.Value]
                 instrs := #[.const () (d 1 Base.Int) (.int 1), box, op, ok]
                 term := .ret () ⟨4⟩, info := () }, propagateAt 5]
  names   := (Array.range 10).map (Name.num .base ·)
  info    := ()

private def f : Func Py.env Unit := fWith box (op3 Py.add.ref ⟨#[], rfl⟩ #[0, 2])

#guard wf f

/-! ## `def g(x): return 1 if x else 2`

    g(%0 : Value) : Except Value Value
      entry:
        %1 = py.truthy %0 ^propagate()    -- %1 : Bool
        branch %1 yes() no()
      yes:
        %2 = const int 1
        %3 = py.intLit %2
        %4 = ok[Value, Value] %3
        ret %4
      no:
        %5 = const int 2
        %6 = py.intLit %5
        %7 = ok[Value, Value] %6
        ret %7
      propagate(%8 : Value):
        %9 = error[Value, Value] %8
        ret %9

`truthy` returns the base `Bool` a `branch` takes, and can fail because `__bool__` is
arbitrary code. -/

/-- The block `s`, returning the integer `k` boxed, from `%n` on. -/
private def retInt (s : String) (n : Nat) (k : Int) : Block Py.env Unit where
  label  := lbl s
  params := #[]
  instrs := #[.const () (d n Base.Int) (.int k),
    .apply () (d (n + 1) Py.Value) Py.intLit.ref ⟨#[], rfl⟩ #[⟨n⟩] #[] #[], mkOk (n + 2) (n + 1)]
  term := .ret () ⟨n + 2⟩
  info := ()

private def gEntry : Block Py.env Unit where
  label  := lbl "entry"
  params := #[d 0 Py.Value]
  instrs := #[.apply () (d 1 Base.Bool) Py.truthy.ref ⟨#[], rfl⟩ #[⟨0⟩] #[to "propagate"] #[]]
  term := .branch () ⟨1⟩ (to "yes") (to "no")
  info := ()

private def g : Func Py.env Unit where
  name    := Py.pn "g"
  params  := gEntry.params
  retType := Py.failing
  blocks  := #[gEntry, retInt "yes" 2 1, retInt "no" 5 2, propagateAt 8]
  names   := (Array.range 10).map (Name.num .base ·)
  info    := ()

#guard wf g

/-! ## What the checker catches

An operand of the wrong type, a handler where none is declared or none where one is, a
result of the wrong type, and the wrong number of operands. -/

-- `add` applied to the base integer rather than to the boxed Python value.
#guard illFormed (fWith box (op3 Py.add.ref ⟨#[], rfl⟩ #[0, 1]))

-- A handler on `intLit`, which cannot fail.
#guard illFormed (fWith
    (.apply () (d 2 Py.Value) Py.intLit.ref ⟨#[], rfl⟩ #[⟨1⟩] #[to "propagate"] #[])
    (op3 Py.add.ref ⟨#[], rfl⟩ #[0, 2]))

-- `add` with no handler: it declares an `err` successor, so a use site must name one.
#guard illFormed (fWith box (op3 Py.add.ref ⟨#[], rfl⟩ #[0, 2] (ks := #[])))

-- `add`'s result is the success type, not `Except`.
#guard illFormed (fWith box (op3 Py.add.ref ⟨#[], rfl⟩ #[0, 2] (t := Py.failing)) (mkOk 4 2))

-- Two operands for a unary operation.
#guard illFormed (fWith box (op3 Py.uSub.ref ⟨#[], rfl⟩ #[0, 2]))

/-! ## Variadic operations

`mkTuple`, `mkDict`, `mkClosure` and `strConcat` end in a variadic run of operands. -/

#guard ((Py.mkTuple.sig (e := Py.env)).variadic.map (·.name)) == some "elems"
#guard ((Py.mkDict.sig (e := Py.env)).variadic.map (·.name)) == some "kvs"
#guard ((Py.mkClosure.sig (e := Py.env)).variadic.map (·.name)) == some "cells"
#guard ((Py.strConcat.sig (e := Py.env)).variadic.map (·.name)) == some "parts"

/-! ## Declarations

The four declarations are verification instructions, of the kinds of `docs/PythonToDyn.md`
("Declarations"): `declareCell` and `declareGlobal` whole-run claims, `declareAttr` and
`declareSubscript` when-run claims. -/

#guard [(Py.declareCell.sig (e := Py.env)), (Py.declareAttr.sig (e := Py.env)),
    (Py.declareSubscript.sig (e := Py.env)), (Py.declareGlobal.sig (e := Py.env))].map
    (fun σ => (σ.verification, σ.whenRun)) ==
  [(true, false), (true, true), (true, true), (true, false)]

/-- `fn` without its last block, the handler, which nothing reaches if no operation fails to
it. -/
private def dropHandler (fn : Func Py.env Unit) : Func Py.env Unit :=
  { fn with blocks := fn.blocks.pop }

-- With no successor, the handler is unreachable, which `Func.Reachable` rules out; without the
-- handler, the function is well formed.
#guard illFormed (fWith box (op3 Py.mkTuple.ref ⟨#[], rfl⟩ #[0, 2, 0] (ks := #[])))
#guard wf (dropHandler (fWith box (op3 Py.mkTuple.ref ⟨#[], rfl⟩ #[0, 2, 0] (ks := #[]))))

-- A variadic run is still typed: a base integer is not a Python value.
#guard illFormed (fWith box (op3 Py.mkTuple.ref ⟨#[], rfl⟩ #[0, 1] (ks := #[])))

/-! ## `py.Completion`'s constructors

Each is an instruction of `Py.env`, with the signature `addData` derived from the group, and
`py.Completion.case` has one successor per constructor, each receiving its payload. -/

example : (Py.Completion.completionReturn.sig (e := Py.env)).typeArgc = 0 := rfl
#guard (Py.Completion.completionReturn.sig (e := Py.env)).argTypes.map (·.name) ==
  #["value"]
#guard (Py.Completion.completionNormal.sig (e := Py.env)).argTypes.isEmpty
#guard (Py.Completion.completionNormal.ref (e := Py.env)).ctorAddr?.map (·.idx) == some 0
#guard (Py.Completion.completionContinue.ref (e := Py.env)).ctorAddr?.map (·.idx) == some 4

/-- `return x` as a completion, then dispatched: only the `return` successor is reached. -/
private def compBlock : Block Py.env Unit where
  label  := lbl "entry"
  params := #[d 0 Py.Value]
  instrs := #[.apply () (d 1 Py.Completion) Py.Completion.completionReturn.ref ⟨#[], rfl⟩ #[⟨0⟩]
    #[] #[]]
  term := .apply () Py.Completion.case.ref ⟨#[], rfl⟩ #[⟨1⟩]
    #[to "normal", to "return", to "raise", to "break", to "continue"] #[]
  info := ()

/-- The successor `s`: given a payload `%n`, it returns it as a success; given none, it is
unreachable. -/
private def arm (s : String) (payload : Option Nat) : Block Py.env Unit :=
  match payload with
  | some n =>
    { label := lbl s, params := #[d n Py.Value]
      instrs := #[mkOk (n + 1) n]
      term := .ret () ⟨n + 1⟩, info := () }
  | none => { label := lbl s, params := #[], instrs := #[], term := .unreachable (), info := () }

private def compFunc : Func Py.env Unit where
  name    := .str .base "comp"
  params  := compBlock.params
  retType := Py.failing
  blocks  := #[compBlock, arm "normal" none, arm "return" (some 2), arm "raise" (some 4),
    arm "break" none, arm "continue" none]
  names   := (Array.range 10).map (Name.num .base ·)
  info    := ()

#guard wf compFunc

-- `completionReturn` takes its payload: one with none is rejected.
#guard illFormed { compFunc with blocks := compFunc.blocks.setIfInBounds 0 { compBlock with
    instrs := #[.apply () (d 1 Py.Completion) Py.Completion.completionReturn.ref ⟨#[], rfl⟩ #[] #[]
      #[]] } }

/-! ## Membership

Membership and non-membership in `Py.env`, for a base name and a `py` name, are decided from the
tree of names of `Py.mem_nameSet`, so their depth grows with the logarithm of the number of
names. -/

example : bn "Unit" ∈ Py.env := by rw [Py.mem_nameSet]; decide
example : .str (.str .base "py") "Value" ∈ Py.env := by rw [Py.mem_nameSet]; decide
example : .str (.str .base "py") "add" ∈ Py.env := by rw [Py.mem_nameSet]; decide
example : .str (.str .base "py") "nope" ∉ Py.env := by rw [Py.mem_nameSet]; decide
example : bn "Nope" ∉ Py.env := by rw [Py.mem_nameSet]; decide

end StrataPython.Dyn.PyEnvTest
