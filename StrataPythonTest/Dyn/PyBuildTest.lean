/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.DDM
public import StrataDyn.DDMRead
public import StrataDyn.WF
public import StrataPython.Dyn.Build
import StrataDyn.Env.WF
-- The builder, the checker and the printer run as compiled code below.
meta import StrataDyn.DDM
meta import StrataDyn.DDMRead
meta import StrataDyn.WF
meta import StrataPython.Dyn.Build
meta import StrataPythonTest.Dyn.TestUtil
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Python functions, emitted

Functions written against `PyBuild`, checked by `Dyn.WF` and printed by the dialect in
`StrataDyn/DDM.lean` of the StrataDyn package: a local as a cell, a failing operation reporting to the enclosing
handler, `try` changing that handler, `finally` by completion, a closure, and globals and
imports.  `StrataDynTest/BuildTest.lean` there has the base-only printing cases.
-/

namespace StrataPython.Dyn.PyBuildTest

open Strata.Dyn

open Strata.Dyn.Build (FailedFunc)

open StrataPython.Dyn.PyBuild

/-- What `buildFunc` gives: a checked function, or the `FailedFunc`. -/
private abbrev Built := Except (FailedFunc Py.env Unit Unit) {fn : Func Py.env Unit // fn.WF}

/-- The build failed because its function is not well formed, not by a misuse. -/
private def rejected (b : Built) : Bool :=
  match b with
  | .error e => e.misuses.isEmpty
  | .ok _ => false

/-- The label `freshLabel base` hands out `n`-th. -/
private def lbl (base : String) (n : Nat) : Label := ⟨.num (.str .base base) n⟩

/-- The successor targets of `fn`'s instructions, in order. -/
private def errTargets (fn : Func Py.env Unit) : Array Label :=
  fn.blocks.flatMap fun b => b.instrs.flatMap fun
    | .apply _ _ _ _ _ ks _ => ks.map (·.label)
    | _ => #[]

/-! ## `def f(x): y = x + 1; return y`

The local `y` is a cell: the assignment is a `refSet` and the read a `refGet`.  `add` can
raise, so it reports to the handler `buildFunc` installs, which returns the failure to
the caller. -/

private def f : Built :=
  buildFunc (Py.pn "f") #["x"] () fun args => do
    let y ← declareLocal "y"
    let _ ← writeSlot y (← emitFailing (.str .base "sum") Py.add.ref #[args[0], ← intLit 1])
    emitReturn (← readSlot y (stem "y"))

#guard f.isOk

-- `buildFunc` passes the parameters as a `Vector` of their number, so an index past them is a
-- compile error.
example : Built := buildFunc (Py.pn "f") #["x"] () fun args => emitReturn args[0]

/--
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
args : Vector ValId #["x"].size
⊢ 1 < #["x"].size
-/
#guard_msgs in
example : Built := buildFunc (Py.pn "f") #["x"] () fun args => emitReturn args[1]

/-- info: module py.f {
  func @py.f(%x.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : py.Value):
      %y.0 : py.Value = py.undef("y")
      %y.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%y.0)
      %int.0 : py.Value = py.intLit(1)
      %sum.0 : py.Value = py.add(%x.0, %int.0) ^propagate.0()
      %set.0 : base.Unit = base.refSet[py.Value](%y.cell.0, %sum.0)
      %y.1 : py.Value = base.refGet[py.Value](%y.cell.0)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%y.1)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept f).1.format {})

/-! ## `def g(): pass`

Falling off the end returns `None`.  Nothing can fail, so nothing reaches the handler, and the
builder drops it: one block is left. -/

private def g : Built :=
  buildFunc (Py.pn "g") #[] () fun _ => emitReturnNone

#guard g.isOk

#guard (g.toOption.map (·.1.blocks.size)) == some 1

/-! ## `def h(x):` / `try: return x.foo` / `except: return None`

Inside `withHandler`, a failing operation reports to the `except` block instead of to the
caller.  The exception arrives as that block's parameter, supplied by the `err`
successor. -/

/-- `h`, whose `except` block declares the exception if `takesExc`. -/
private def hWith (takesExc : Bool) : Built :=
  buildFunc (Py.pn "h") #["x"] () fun args => do
    let except ← freshLabel [Py.Value]
    withHandler except do emitReturn (← getAttr args[0] "foo")
    -- `except:` — the exception is bound and ignored.  Opening the block without it takes the
    -- untyped layer, `Build.Raw`.
    if takesExc then discard <| startBlockWith except (.str .base "exc")
    else Build.Raw.startBlock (env := Py.env) (α := Unit) except.label
    emitReturnNone

private def h : Built := hWith true

#guard h.isOk

-- The blocks in the order they were finished: the body and the `except` block.  The builder
-- drops the propagating handler `buildFunc` installs: nothing outside the `try` can fail, so
-- nothing reaches it.
#guard (h.toOption.map (·.1.blocks.map (·.label))) == some #[lbl "entry" 0, lbl "bb" 0]

-- The `attr` failure goes to the `except` block, `bb.0`, not to the caller's handler.
#guard (h.toOption.map (errTargets ·.1)) == some #[lbl "bb" 0]

-- A handler must take the exception: `err` supplies it to its target, so an `except`
-- block that declares no parameter is ill formed.
#guard rejected (hWith false)

/-! ## `raise x` under a handler with a pre-bound argument

`raiseTo e` passes `e` after the arguments the enclosing handler pre-binds, as an `err`
successor does.  Here the handler `bb.0(c, exc)` pre-binds `c` to `None`. -/

private def r : Built :=
  buildFunc (Py.pn "r") #["x"] () fun args => do
    let k ← freshLabel [Py.Value, Py.Value]
    let c ← noneLit
    withHandlerTo (k.goto.bind (value c)) do jump (← raiseTo args[0])
    let .cons _ (.cons pe .nil) ← Emit.startBlock k (.str .base "exc")
    emitReturn pe.id

#guard r.isOk

/-- Whether the entry block jumps with two arguments, the second its parameter `x`. -/
private def raisesX (fn : Func Py.env Unit) : Bool :=
  fn.blocks[0]?.any fun b =>
    let .apply _ _ _ _ ks _ := b.term
    let args := ks.flatMap (·.args)
    args.size == 2 && args[1]? == (b.params.map (·.id))[0]?

-- The entry block jumps to `bb.0` with `None`, then `x`.
#guard r.toOption.any (raisesX ·.1)

/-! ## `try` / `finally`, by completion

    def k(x):
      try:
        return x.foo
      finally:
        x.cleanup

`tryFinally` emits the `finally` body once, in `fin.0`, reached from both exits of the `try`
with how it finished: `return` with the value, or `raise` from `finRaise.0`.  The body runs
after `pushPending`, so a raise reaching it makes its exception the one being handled.  It
ends by restoring the exception handled before, then one `py.Completion.case` with a
successor per constructor, each binding its own payload, so `val` exists only on the path
where the completion is a `return`.  A failure in the cleanup goes to `superseded.0`, which
restores the exception handled before and raises to the enclosing handler, so it supersedes
what was pending. -/

private def k : Built :=
  buildFunc (Py.pn "k") #["x"] () fun args => do
    let x := args[0]
    discard <| tryFinally
      (fun fin => do jump (fin.goto.bind (← compReturn (← getAttr x "foo"))))
      (fun _ => discard <| getAttr x "cleanup")
      (fun _ => pure { normal := .block "normal" fun _ => emitReturnNone
                       «return» := .block "ret" fun v => emitReturn v.id
                       raise := .block "raise" emitPropagate })

#guard k.isOk

-- The cleanup body appears once: block 2, between `pushPending` and `popExcept`, then the
-- dispatch.
#guard (k.toOption.map fun k => (k.1.blocks.map (·.instrs.size))[2]?) == some (some 4)

-- Ten blocks: the entry, `finRaise` and `fin`; the five successors of the dispatch,
-- `return` and `raise` taking their payload and fall-through, `break` and `continue` taking
-- none; `superseded`; and `buildFunc`'s propagating handler.
#guard (k.toOption.map (·.1.blocks.size)) == some 10

/-- A `finally` body that always leaves by itself, here by returning, emits no dispatch: only
the entry, `finRaise` and `fin`.  Nothing in it can fail, so nothing reaches `superseded` or the
propagating handler, and the builder drops them. -/
private def kReturns : Built :=
  buildFunc (Py.pn "k") #["x"] () fun args => do
    let x := args[0]
    discard <| tryFinally
      (fun _ => discard <| getAttr x "foo")
      (fun prev => do
        discard <| emitEffect (.str .base "pop") Py.popExcept.ref #[prev]
        emitReturnNone)
      (fun _ => pure { normal := .unreachable, «return» := .unreachable, raise := .unreachable })

#guard kReturns.isOk

#guard (kReturns.toOption.map (·.1.blocks.size)) == some 3

/-- Under a handler `bb.0(c, exc)` that pre-binds `c`, a failure in the cleanup reaches
`superseded.0`, which raises to `bb.0` with `c`, then the failure. -/
private def kBound : Built :=
  buildFunc (Py.pn "k") #["x"] () fun args => do
    let x := args[0]
    let h ← freshLabel [Py.Value, Py.Value]
    let c ← noneLit
    let hc := h.goto.bind (value c)
    withHandlerTo hc do
      discard <| tryFinally (fun _ => pure ()) (fun _ => discard <| getAttr x "cleanup")
        (fun _ => pure { normal := .block "normal" fun _ => emitReturnNone
                         «return» := .unreachable
                         raise := .block "raise" fun e => jump (hc.bind e) })
    let .cons _ (.cons pe .nil) ← Emit.startBlock h (.str .base "exc")
    emitReturn pe.id

/-- Whether `superseded.0` jumps to `bb.0` with two arguments, the second its parameter. -/
private def supersededPassesExc (fn : Func Py.env Unit) : Bool :=
  fn.blocks.any fun b =>
    let .apply _ _ _ _ ks _ := b.term
    let args := ks.flatMap (·.args)
    b.label == lbl "superseded" 0 && ks.map (·.label) == #[lbl "bb" 0] &&
      args.size == 2 && args[1]? == (b.params.map (·.id))[0]?

#guard kBound.isOk

#guard kBound.toOption.any (supersededPassesExc ·.1)

/-- info: module py.k {
  func @py.k(%x.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : py.Value):
      %foo.0 : py.Value = py.attr(%x.0, "foo") ^finRaise.0()
      %comp.0 : py.Completion = py.completionReturn(%foo.0)
      jump ^fin.0(%comp.0)
    finRaise.0(%exc.0 : py.Value):
      %comp.1 : py.Completion = py.completionRaise(%exc.0)
      jump ^fin.0(%comp.1)
    fin.0(%pending.0 : py.Completion):
      %prev.0 : py.Value = py.pushPending(%pending.0)
      %cleanup.0 : py.Value = py.attr(%x.0, "cleanup") ^superseded.0()
      %pop.0 : base.Unit = py.popExcept(%prev.0)
      py.Completion.case(%pending.0) ^normal.0() ^ret.0() ^raise.0() ^unreachable.0() ^unreachable.1()
    normal.0():
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    ret.0(%val.0 : py.Value):
      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%val.0)
      ret(%ret.1)
    raise.0(%exc.1 : py.Value):
      %exc.2 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.1)
      ret(%exc.2)
    unreachable.0():
      unreachable
    unreachable.1():
      unreachable
    superseded.0(%exc.3 : py.Value):
      %pop.1 : base.Unit = py.popExcept(%prev.0)
      jump ^propagate.0(%exc.3)
    propagate.0(%exc.4 : py.Value):
      %exc.5 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.4)
      ret(%exc.5)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept k).1.format {})

/-! ## A closure

    def outer(x):
      def inner():
        return x          # captures `x` by cell, read late
      return inner

`inner` is a function of the module: `emitFunc` names it, and the module's check verifies
that the module defines it.  It takes the cell object it captures, then `args` and `kwargs`, as
every translated function does.  `mkClosure` pairs the code with the cell object holding `x`.  The
two functions are printed as a module. -/

private def inner : Built :=
  buildFuncTyped (Py.pn "inner")
      #[(cellStem "x", Py.CellObj), (stem "args", Py.Value), (stem "kwargs", Py.Value)] ()
      fun args => do
    emitReturn (← readSlot { id := args[0], kind := .cellObj } (stem "x"))

/-- `outer`, whose closure names `target` and captures the cell object holding `x`, or `x` itself
if `byValue`. -/
private def outerWith (target : Name) (byValue : Bool) : Built :=
  buildFunc (Py.pn "outer") #["x"] () fun args => do
    let cell ← declareLocal "x" .cellObj
    let _ ← writeSlot cell args[0]
    emitReturn (← mkClosure (← emitFunc target #[Py.CellObj, Py.Value, Py.Value]) #[Py.CellObj]
      #[if byValue then args[0] else cell.id] "inner" "m")

/-- The module of `outer`, whose closure names `target` and captures `x` as `outerWith` does,
and `inner`. -/
private def closuresWith (target : Name) (byValue : Bool) :
    Except (FailedFunc Py.env Unit Unit) (Module.Raw Py.env Unit) :=
  return { name := Py.pn "closures", funcs := #[(← outerWith target byValue).1, (← inner).1],
           info := () }

private def closures : Except (FailedFunc Py.env Unit Unit) (Module.Raw Py.env Unit) :=
  closuresWith (Py.pn "inner") false

-- No name has a `.` inside a segment: `x.cell` is two segments.
#guard match closures with | .ok m => (TestUtil.dottedNames m).isEmpty | .error _ => false

/-- info: module py.closures {
  func @py.outer(%x.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : py.Value):
      %x.cell.0 : py.CellObj = py.mkCell
      %set.0 : base.Unit = py.cellSet(%x.cell.0, %x.0)
      %clo.0 : py.Value = py.mkClosure[[py.CellObj]](@py.inner, "inner", "m", %x.cell.0)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%clo.0)
      ret(%ret.0)
  }
  func @py.inner(%x.cell.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%x.cell.0 : py.CellObj, %args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = py.cellGet(%x.cell.0)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%x.0)
      ret(%ret.0)
  }
} -/
#guard_msgs in
#eval do
  match (← IO.ofExcept closures).check with
  | .ok m => IO.println m
  | .error bad => IO.println s!"not well formed: {bad.map ToDDM.nameText}"

/-! A code pointer to a function the module does not define: each function is well formed on
its own, and the module names the one with the dangling reference. -/

/-- info: not well formed: #[py.outer] -/
#guard_msgs in
#eval do
  match (← IO.ofExcept (closuresWith (Py.pn "nonesuch") false)).check with
  | .ok _ => IO.println "well formed"
  | .error bad => IO.println s!"not well formed: {bad.map ToDDM.nameText}"

-- Assembled from the checked functions, the module is rejected the same way.
#guard match outerWith (Py.pn "nonesuch") false, inner with
  | .ok o, .ok i => match Module.ofChecked (Py.pn "closures") #[o, i] () with
    | .error bad => bad == #[Py.pn "outer"]
    | .ok _ => false
  | _, _ => false

-- A closure captures cell objects, so that a late read sees a late write.  Passing the value
-- instead is ill typed.
#guard rejected (outerWith (Py.pn "inner") true)

/-! ## Globals and imports

    import a.b
    import a.b as c
    from a.b import x as y
    n = n + 1

A module body, so every name is a global of module `m`.  `import a.b` imports `a.b` and binds
the package `a`; the other two bind what they import. -/

private def globals : Built :=
  buildFunc (Py.pn "<module>") #[] () fun _ => do
    let _ ← importModule "a.b"
    let _ ← writeGlobal "m" "a" (← importModule "a")
    let _ ← writeGlobal "m" "c" (← importModule "a.b")
    let _ ← writeGlobal "m" "y" (← importFrom "a.b" "x")
    let n ← loadGlobal "m" "n"
    let sum ← emitFailing (.str .base "sum") Py.add.ref #[n, ← intLit 1]
    let _ ← writeGlobal "m" "n" sum
    emitReturnNone

#guard globals.isOk

/--
info: module |py.<module>| {
  func @|py.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %mod.0 : py.Value = py.importModule("a.b") ^propagate.0()
      %mod.1 : py.Value = py.importModule("a") ^propagate.0()
      %globals.0 : py.Value = py.moduleDict("m")
      %str.0 : py.Value = py.strLit("a")
      %store.0 : base.Unit = py.setItem(%globals.0, %str.0, %mod.1) ^propagate.0()
      %mod.2 : py.Value = py.importModule("a.b") ^propagate.0()
      %globals.1 : py.Value = py.moduleDict("m")
      %str.1 : py.Value = py.strLit("c")
      %store.1 : base.Unit = py.setItem(%globals.1, %str.1, %mod.2) ^propagate.0()
      %x.0 : py.Value = py.importFrom("a.b", "x") ^propagate.0()
      %globals.2 : py.Value = py.moduleDict("m")
      %str.2 : py.Value = py.strLit("y")
      %store.2 : base.Unit = py.setItem(%globals.2, %str.2, %x.0) ^propagate.0()
      %n.2 : py.Value = py.loadGlobal("m", "n") ^propagate.0()
      %int.0 : py.Value = py.intLit(1)
      %sum.0 : py.Value = py.add(%n.2, %int.0) ^propagate.0()
      %globals.3 : py.Value = py.moduleDict("m")
      %str.3 : py.Value = py.strLit("n")
      %store.3 : base.Unit = py.setItem(%globals.3, %str.3, %sum.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}
-/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept globals).1.format {})

/-! ## A function named like an operation

    def add(*args, **kwargs):          # in module `m`
      add              # the function itself
      return args + args

The function `m.add` prints as `@m.add`, in its header and in the constant that refers to it,
so neither reads as the operation `py.add`.  It takes `args` and `kwargs`, as every translated
function does, and its closure captures nothing. -/

private def mAdd : Name := .str (.str .base "m") "add"

private def addFn : Built :=
  buildFunc mAdd #["args", "kwargs"] () fun args => do
    let _ ← funcValue mAdd "add" "m"
    emitReturn (← emitFailing (.str .base "sum") Py.add.ref #[args[0], args[0]])

-- It refers to itself, so it is a module on its own.
#guard addFn.toOption.any fun f => (Module.ofChecked mAdd #[f] ()).isOk

/-- info: module m.add {
  func @m.add(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %clo.0 : py.Value = py.mkClosure[[]](@m.add, "add", "m")
      %sum.0 : py.Value = py.add(%args.0, %args.0) ^propagate.0()
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%sum.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept addFn).1.format {})

/-! ## Misuse

Emitting where no block is open, or leaving a block open, is an error, and `buildFunc`
fails. -/

/-- The errors `buildFunc` fails with for `body`, as the body of a function of `x`, or none. -/
private def errors (body : Vector ValId 1 → PyM Unit Unit) : Array String :=
  match buildFunc (Py.pn "f") #["x"] () body with
  | .ok _ => #[]
  | .error e => e.misuses

/-- A write after `return None`, which has closed the block. -/
private def writeAfterReturn (args : Vector ValId 1) : PyM Unit Unit := do
  let y ← declareLocal "y"
  emitReturnNone
  let _ ← writeSlot y args[0]

/-- info: #["instruction %6 emitted with no block open"] -/
#guard_msgs in
#eval errors writeAfterReturn

/-- A body that never closes the entry block: the handler would open over it. -/
private def entryLeftOpen (args : Vector ValId 1) : PyM Unit Unit := do
  let y ← declareLocal "y"
  let _ ← writeSlot y args[0]

/-- info: #["block propagate.0 opened while block entry.0 is open"] -/
#guard_msgs in
#eval errors entryLeftOpen

/-! ## `def p(xs): return [x * 2 for x in xs if x]`

A list comprehension: `listComp` runs the `for` clause, `compIf` the filter, and `compAppend`
adds the element.  `x` is the item itself here; the translator keeps it in a cell. -/

/-- The `err` successors of `bs`' instructions, regions included, in order. -/
private partial def errTargetsDeep (bs : Array (Block Py.env Unit)) : List Label :=
  bs.toList.flatMap fun b => b.instrs.toList.flatMap fun
    | .apply _ _ _ _ _ ks rs =>
      ks.toList.map (·.label) ++ rs.toList.flatMap (errTargetsDeep ·.blocks)
    | _ => []

private def p : Built :=
  buildFunc (Py.pn "p") #["xs"] () fun args => do
    let r ← listComp args[0] fun out x => do
      compIf (fun t f => do branch (← truthy x) t f)
        (compAppend out do emitFailing (.str .base "mult") Py.mult.ref #[x, ← intLit 2])
    emitReturn r

#guard p.isOk

-- Ids follow the printed order: each operation's result before its regions' values.
#guard p.toOption.any (decide ·.1.Canonical)

/-- info: module py.p {
  func @py.p(%xs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%xs.0 : py.Value):
      %list.0 : py.Value = py.listComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
          %if.0 : base.Unit = py.compIf ^propagate.1() {
            cond.0():
              %cond.0 : base.Bool = py.truthy(%item.0) ^propagate.2()
              branch(%cond.0) ^true.0() ^false.0()
            true.0():
              %ok.0 : base.Except(py.Value, base.Bool) = base.ok[py.Value, base.Bool](true)
              ret(%ok.0)
            false.0():
              %ok.1 : base.Except(py.Value, base.Bool) = base.ok[py.Value, base.Bool](false)
              ret(%ok.1)
            propagate.2(%exc.0 : py.Value):
              %exc.1 : base.Except(py.Value, base.Bool) = base.error[py.Value, base.Bool](%exc.0)
              ret(%exc.1)
          } {
            then.0():
              %append.0 : base.Unit = py.compAppend(%out.0) ^propagate.3() {
                elt.0():
                  %int.0 : py.Value = py.intLit(2)
                  %mult.0 : py.Value = py.mult(%item.0, %int.0) ^propagate.4()
                  %ok.2 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%mult.0)
                  ret(%ok.2)
                propagate.4(%exc.2 : py.Value):
                  %exc.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.2)
                  ret(%exc.3)
              }
              %unit.0 : base.Unit = base.unit
              %ok.3 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
              ret(%ok.3)
            propagate.3(%exc.4 : py.Value):
              %exc.5 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.4)
              ret(%exc.5)
          }
          %unit.1 : base.Unit = base.unit
          %ok.4 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.1)
          ret(%ok.4)
        propagate.1(%exc.6 : py.Value):
          %exc.7 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.6)
          ret(%exc.7)
      }
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%list.0)
      ret(%ret.0)
    propagate.0(%exc.8 : py.Value):
      %exc.9 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.8)
      ret(%exc.9)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept p).1.format {})

-- Each failure goes to the nearest handler: the `listComp`'s to the function's, the
-- `compIf`'s and `compAppend`'s to their enclosing region's, `truthy`'s and `mult`'s to theirs.
#guard match p with
  | .ok fn => errTargetsDeep fn.1.blocks ==
    [lbl "propagate" 0, lbl "propagate" 1, lbl "propagate" 2, lbl "propagate" 3,
      lbl "propagate" 4]
  | .error _ => false

/-! ## `def q(xs, ys): return {x: y for x in xs for y in ys}`

A dict comprehension with two `for` clauses: the second is a `compFor` in the first's region,
and `compStore` runs the key region, then the value region. -/

private def q : Built :=
  buildFunc (Py.pn "q") #["xs", "ys"] () fun args => do
    let r ← dictComp args[0] fun out x => do
      compFor args[1] fun y => compStore out (pure x) (pure y)
    emitReturn r

#guard q.isOk

#guard q.toOption.any (decide ·.1.Canonical)

/-- info: module py.q {
  func @py.q(%xs.0 : py.Value, %ys.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%xs.0 : py.Value, %ys.0 : py.Value):
      %dict.0 : py.Value = py.dictComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.DictAcc, %item.0 : py.Value):
          %for.0 : base.Unit = py.compFor(%ys.0) ^propagate.1() {
            each.1(%item.1 : py.Value):
              %store.0 : base.Unit = py.compStore(%out.0) ^propagate.2() {
                key.0():
                  %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
                  ret(%ok.0)
              } {
                value.0():
                  %ok.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.1)
                  ret(%ok.1)
              }
              %unit.0 : base.Unit = base.unit
              %ok.2 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
              ret(%ok.2)
            propagate.2(%exc.0 : py.Value):
              %exc.1 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.0)
              ret(%exc.1)
          }
          %unit.1 : base.Unit = base.unit
          %ok.3 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.1)
          ret(%ok.3)
        propagate.1(%exc.2 : py.Value):
          %exc.3 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.2)
          ret(%exc.3)
      }
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%dict.0)
      ret(%ret.0)
    propagate.0(%exc.4 : py.Value):
      %exc.5 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.4)
      ret(%exc.5)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept q).1.format {})

/-! ## `def s(xs): return {x for x in xs}`

A set comprehension: `compAdd` adds the element, and can raise, so its `err` successor is its
region's handler. -/

private def s : Built :=
  buildFunc (Py.pn "s") #["xs"] () fun args => do
    let r ← setComp args[0] fun out x => compAdd out (pure x)
    emitReturn r

#guard s.isOk

#guard s.toOption.any (decide ·.1.Canonical)

/-- info: module py.s {
  func @py.s(%xs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%xs.0 : py.Value):
      %set.0 : py.Value = py.setComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.SetAcc, %item.0 : py.Value):
          %add.0 : base.Unit = py.compAdd(%out.0) ^propagate.1() {
            elt.0():
              %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
              ret(%ok.0)
          }
          %unit.0 : base.Unit = base.unit
          %ok.1 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
          ret(%ok.1)
        propagate.1(%exc.0 : py.Value):
          %exc.1 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.0)
          ret(%exc.1)
      }
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%set.0)
      ret(%ret.0)
    propagate.0(%exc.2 : py.Value):
      %exc.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.2)
      ret(%exc.3)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept s).1.format {})

#guard match s with
  | .ok fn => errTargetsDeep fn.1.blocks == [lbl "propagate" 0, lbl "propagate" 1]
  | .error _ => false

/-! ## A region that ends by raising

Its body jumps to the region's own handler, so only the terminator names it, and the handler is
still emitted. -/

private def raisesInEach : Built :=
  buildFunc (Py.pn "r") #["xs"] () fun args => do
    let _ ← listComp args[0] fun _ x => do jump (← raiseTo x)
    emitReturnNone

#guard raisesInEach.isOk

#guard raisesInEach.toOption.any (decide ·.1.Canonical)

/-- info: module py.r {
  func @py.r(%xs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%xs.0 : py.Value):
      %list.0 : py.Value = py.listComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
          jump ^propagate.1(%item.0)
        propagate.1(%exc.0 : py.Value):
          %exc.1 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.0)
          ret(%exc.1)
      }
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.2 : py.Value):
      %exc.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.2)
      ret(%exc.3)
  }
} -/
#guard_msgs in
#eval do IO.println ((← IO.ofExcept raisesInEach).1.format {})

/-- The printed module `m`, read back in `Py.env` and printed again, or the reader's
diagnostics. -/
private def readBack (m : Module.Raw Py.env Unit) : IO Unit := do
  match ← Module.read Py.env (m.format .full) "t.dyn" with
  | .error e => IO.println e
  | .ok m' => IO.println (if m'.format .full == m.format .full then "same" else "different")

/-- info: same -/
#guard_msgs in
#eval do
  readBack { name := Py.pn "comps", funcs := #[(← IO.ofExcept p).1, (← IO.ofExcept q).1,
    (← IO.ofExcept s).1], info := () }

/-! ## A module of the functions above -/

private def m : Except (FailedFunc Py.env Unit Unit) (Module.Raw Py.env Unit) :=
  return { name := Py.pn "test", funcs := #[(← f).1, (← g).1, (← h).1, (← k).1, (← p).1],
           info := () }

#guard match m with | .ok m => (TestUtil.dottedNames m).isEmpty | .error _ => false

/-! ## Blocks the entry does not reach

The builder drops them.  Two shapes the translator's `try` lowering emits: a clause's `clear`
block that nothing enters, jumping to the `unwind` block a reachable clause test also fails to;
and a `catch` block that nothing enters, using a value the entry defines after its first failing
instruction.  Under the flat parent the first would pull `unwind` above `catch`, where `%prev.0`
is defined, and the second would not see `%ns.0`. -/

/-- `except KeyError as e: continue` in a function: `clear.0` has no predecessor. -/
private def leave : Except (FailedFunc Py.env Unit Unit) {fn : Func Py.env Unit // fn.WF} :=
  buildFuncTyped (Py.pn "leave") #[(stem "f", Py.Value)] () fun ps => do
    let f := ps[0]
    let catchL ← freshLabel [Py.Value] "catch"
    let clearL ← freshLabel [Py.Value] "clear"
    let unwindL ← freshLabel [Py.Value] "unwind"
    let join ← freshLabel [] "join"
    let outer ← handler
    withHandler catchL do
      let _ ← emitFailing (.str .base "call") Py.getItem.ref #[f, f]
    jump join.goto
    let exc ← startBlockWith catchL (.str .base "exc")
    let prev ← emitTotal (.str .base "prev") Py.mkTuple.ref #[exc.id]
    withHandler unwindL do
      let _ ← emitFailing (.str .base "match") Py.getItem.ref #[exc.id, exc.id]
    jump join.goto
    let x ← startBlockWith clearL (.str .base "exc")
    jump (unwindL.goto.bind x)
    let y ← startBlockWith unwindL (.str .base "exc")
    let _ ← emitTotal (.str .base "pop") Py.mkTuple.ref #[prev]
    jump (outer.bind y)
    startBlock join
    emitReturnNone

/-- info: module py.leave {
  func @py.leave(%f.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%f.0 : py.Value):
      %call.0 : py.Value = py.getItem(%f.0, %f.0) ^catch.0()
      jump ^join.0()
    catch.0(%exc.0 : py.Value):
      %prev.0 : py.Value = py.mkTuple(%exc.0)
      %match.0 : py.Value = py.getItem(%exc.0, %exc.0) ^unwind.0()
      jump ^join.0()
    unwind.0(%exc.2 : py.Value):
      %pop.0 : py.Value = py.mkTuple(%prev.0)
      jump ^propagate.0(%exc.2)
    join.0():
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.3 : py.Value):
      %exc.4 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.3)
      ret(%exc.4)
  }
} -/
#guard_msgs in
#eval match leave with
  | .ok f => IO.println (f.1.format {})
  | .error e => IO.println (toString e)

/-- `try: pass` / `except Exception: ...` in a class body: `catch.0` has no predecessor. -/
private def classBody : Except (FailedFunc Py.env Unit Unit) {fn : Func Py.env Unit // fn.WF} :=
  buildFuncTyped (Py.pn "C_body") #[(stem "args", Py.Value)] () fun ps => do
    let args := ps[0]
    let ns ← emitFailing (.str .base "ns") Py.getItem.ref #[args, ← intLit 0]
    let catchL ← freshLabel [Py.Value] "catch"
    let join ← freshLabel [] "join"
    jump join.goto
    let exc ← startBlockWith catchL (.str .base "exc")
    let _ ← emitFailing (.str .base "Exception") Py.getItem.ref #[ns, exc.id]
    jump join.goto
    startBlock join
    emitReturnNone

/-- info: module py.C_body {
  func @py.C_body(%args.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value):
      %int.0 : py.Value = py.intLit(0)
      %ns.0 : py.Value = py.getItem(%args.0, %int.0) ^propagate.0()
      jump ^join.0()
    join.0():
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.1 : py.Value):
      %exc.2 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.1)
      ret(%exc.2)
  }
} -/
#guard_msgs in
#eval match classBody with
  | .ok f => IO.println (f.1.format {})
  | .error e => IO.println (toString e)

/-! ## The function's exit inside a region

`return` and a propagated failure leave by the function's exit.  Inside a region's body, such as
a `py.compFor` body, that exit would leave the region instead, so `buildFunc` rejects them
there. -/

/-- Whether `buildFunc` accepts `body`, as the body of a function of `x`. -/
private def builds (body : Vector ValId 1 → PyM Unit Unit) : Bool :=
  (buildFunc (Py.pn "f") #["x"] () body).isOk

/-- A `for` clause whose body returns, or, for `wrong = false`, a return after it only. -/
private def returnInRegion (wrong : Bool) (args : Vector ValId 1) : PyM Unit Unit := do
  compFor args[0] fun _ => if wrong then emitReturnNone else pure ()
  emitReturnNone

#guard builds (returnInRegion false)
/-- info: #["the function's exit is used inside region each.0, which it does not leave"] -/
#guard_msgs in
#eval errors (returnInRegion true)

/-- A `for` clause whose body propagates its item as a failure, or, for `wrong = false`, a
propagation of the function's argument after it. -/
private def propagateInRegion (wrong : Bool) (args : Vector ValId 1) : PyM Unit Unit := do
  compFor args[0] fun x => if wrong then emitPropagate (value x) else pure ()
  emitPropagate (value args[0])

#guard builds (propagateInRegion false)
/-- info: #["the function's exit is used inside region each.0, which it does not leave"] -/
#guard_msgs in
#eval errors (propagateInRegion true)

/-- A raising operation in a `for` clause's body whose handler is the function's exit.  `Build.withExit`
gives that exit the type of a handler, so no function built this way is well formed; the test pins
only the misuse that the handler's check records. -/
private def handlerInRegion (args : Vector ValId 1) : PyM Unit Unit := do
  Build.withExit (env := Py.env) (α := Unit) (m := PyM Unit) Py.Value fun k =>
    compFor args[0] fun x => withHandlerTo k (discard <| getAttr x "foo")
  emitReturnNone

/-- info: #["the function's exit is used inside region each.0, which it does not leave"] -/
#guard_msgs in
#eval errors handlerInRegion

end StrataPython.Dyn.PyBuildTest
