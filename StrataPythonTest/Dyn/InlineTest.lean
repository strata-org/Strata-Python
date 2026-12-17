/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Inline
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.Inline
meta import StrataDyn.DDMRead
meta import StrataDyn.DDM
import StrataDyn.Env.WF
meta import StrataDyn.Env.WF
import StrataDyn.Build
meta import StrataDyn.Build

set_option autoImplicit false

/-!
# The splice and the un-inlining check on a small module

`base` is the module of a script with two helpers, `h` (a branch and two returns) and `g` (a `try`
whose handler returns), each called once from `main`, after ref-to-reg. `stage` inlines both. Most
cases below change the result or the record in one way, as a wrong splice would, and the
un-inlining check (`Inline.check`) must reject it: a copied instruction's range, a copy block moved
first, a jump into a copy, a copy operand that names a value of `main`, an instruction of `main`
dropped and listed in the record, a helper return left as a return, a wrong value passed to the
continuation or to the error target, the fold of the wrong tuple, the two helpers swapped in the
record, a lie in the record's offset, the copies of `h` and `g` put at each other's call sites with
a record that says so, `main`'s own store listed as a helper's definition, a fold that maps another
value than the bound arguments, an input whose binding of `h` or whose call of `h` breaks one of
the fold's preconditions or the order of the definitions (with the stage's result and a record
that says so), a continuation in the record other than the stage's, `main` named as a helper, two copies with one root, and a global of the result that no constant names. The last
cases are refusals of the stage: a helper that returns through a block parameter, a helper with an attribute, a helper
whose global `main` reads in its contract, a global that no constant names, a binding or a
default that names the function or a parameter by a value read from a cell, a use of the module's
dict that the check of `GlobalUses.lean` refuses, a helper's global deleted or written twice, a
helper's or `main`'s global read through the module's dict, a helper stored with another error
target than `main`, and a use of the result of a helper's store. The last cases are ones that the
stage accepts: a write of another global between two helpers' definitions, a second lookup of the
module's dict that the stores of `h`, or of `h` and `g`, use, and a closure of `h` whose name an
instruction computes. The inlined module's body keeps that lookup and that instruction.
-/

namespace StrataPython.Dyn.InlineTest

open Strata.Dyn StrataPython.Dyn

/-- A script with the helpers `h` and `g`, each called once from `main`, after ref-to-reg. -/
private def base : String := r#"module u {
  func @|u.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      jump ^start.0()
    start.0():
      %globals.0 : py.Value = py.moduleDict("u")
      %str.0 : py.Value = py.strLit("u")
      %__name__.key.0 : py.Value = py.strLit("__name__")
      %set.0 : base.Unit = py.setItem(%globals.0, %__name__.key.0, %str.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %__doc__.key.0 : py.Value = py.strLit("__doc__")
      %set.1 : base.Unit = py.setItem(%globals.0, %__doc__.key.0, %none.0) ^propagate.0()
      %clo.0 : py.Value = py.mkClosure[[]](@u.h, "h", "u")
      %h.key.0 : py.Value = py.strLit("h")
      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()
      %clo.1 : py.Value = py.mkClosure[[]](@u.g, "g", "u")
      %g.key.0 : py.Value = py.strLit("g")
      %set.3 : base.Unit = py.setItem(%globals.0, %g.key.0, %clo.1) ^propagate.0()
      %clo.2 : py.Value = py.mkClosure[[]](@u.main, "main", "u")
      %main.key.0 : py.Value = py.strLit("main")
      %set.4 : base.Unit = py.setItem(%globals.0, %main.key.0, %clo.2) ^propagate.0()
      %main.0 : py.Value = py.loadGlobal("u", "main") ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple
      %kwargs.0 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%main.0, %tuple.0, %kwargs.0) ^propagate.0()
      %none.1 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.1)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.h(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %a.0 : py.Value = py.undef("a")
      %a.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%a.0)
      %a.1 : py.Value = py.undef("a")
      %defaults.0 : py.Value = py.mkTuple(%a.1)
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "h", 0, 1, false, false, "a") ^propagate.0()
      %a.2 : py.Value = py.tupleGet(%bound.0, 0)
      jump ^start.0()
    start.0():
      %a.4 : py.Value = py.requireDefined(%a.2, "a", "UnboundLocalError", "cannot access local variable 'a' where it is not associated with a value") ^propagate.0()
      %int.0 : py.Value = py.intLit(0)
      %gt.0 : py.Value = py.gt(%a.4, %int.0) ^propagate.0()
      %cond.0 : base.Bool = py.truthy(%gt.0) ^propagate.0()
      branch(%cond.0) ^then.0() ^else.0()
    then.0():
      %int.1 : py.Value = py.intLit(1)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%int.1)
      ret(%ret.0)
    else.0():
      jump ^join.0()
    join.0():
      %a.6 : py.Value = py.requireDefined(%a.2, "a", "UnboundLocalError", "cannot access local variable 'a' where it is not associated with a value") ^propagate.0()
      %int.2 : py.Value = py.intLit(1)
      %add.0 : py.Value = py.add(%a.6, %int.2) ^propagate.0()
      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
      ret(%ret.1)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.g(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %b.0 : py.Value = py.undef("b")
      %b.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%b.0)
      %b.1 : py.Value = py.undef("b")
      %defaults.0 : py.Value = py.mkTuple(%b.1)
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "g", 0, 1, false, false, "b") ^propagate.0()
      %b.2 : py.Value = py.tupleGet(%bound.0, 0)
      jump ^start.0()
    start.0():
      %b.4 : py.Value = py.requireDefined(%b.2, "b", "UnboundLocalError", "cannot access local variable 'b' where it is not associated with a value") ^catch.0()
      %list.0 : py.Value = py.mkList(%b.4)
      %int.0 : py.Value = py.intLit(0)
      %item.0 : py.Value = py.getItem(%list.0, %int.0) ^catch.0()
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
      ret(%ret.0)
    catch.0(%exc.0 : py.Value):
      %prev.0 : py.Value = py.pushExcInfo(%exc.0)
      %IndexError.0 : py.Value = py.loadGlobal("u", "IndexError") ^unwind.0()
      %match.0 : base.Bool = py.excMatch(%exc.0, %IndexError.0) ^unwind.0()
      branch(%match.0) ^except.0() ^next.0()
    except.0():
      %int.1 : py.Value = py.intLit(0)
      %pop.0 : base.Unit = py.popExcept(%prev.0)
      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%int.1)
      ret(%ret.1)
    next.0():
      jump ^unwind.0(%exc.0)
    unwind.0(%exc.1 : py.Value):
      %pop.1 : base.Unit = py.popExcept(%prev.0)
      jump ^propagate.0(%exc.1)
    propagate.0(%exc.2 : py.Value):
      %exc.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.2)
      ret(%exc.3)
  }
  func @u.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = py.undef("x")
      %x.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%x.0)
      %r.0 : py.Value = py.undef("r")
      %r.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%r.0)
      %s.0 : py.Value = py.undef("s")
      %s.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%s.0)
      %defaults.0 : py.Value = py.mkTuple
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "main", 0, 0, false, false) ^propagate.0()
      jump ^start.0()
    start.0():
      %int.0 : py.Value = py.intLit(10)
      %h.0 : py.Value = py.loadGlobal("u", "h") ^propagate.0()
      %x.2 : py.Value = py.requireDefined(%int.0, "x", "UnboundLocalError", "cannot access local variable 'x' where it is not associated with a value") ^propagate.0()
      %int.1 : py.Value = py.intLit(5)
      %add.0 : py.Value = py.add(%x.2, %int.1) ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple(%add.0)
      %kwargs.1 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%h.0, %tuple.0, %kwargs.1) ^propagate.0()
      %g.0 : py.Value = py.loadGlobal("u", "g") ^propagate.0()
      %r.2 : py.Value = py.requireDefined(%call.0, "r", "UnboundLocalError", "cannot access local variable 'r' where it is not associated with a value") ^propagate.0()
      %tuple.1 : py.Value = py.mkTuple(%r.2)
      %kwargs.2 : py.Value = py.mkKwargs
      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
      %print.0 : py.Value = py.loadGlobal("u", "print") ^propagate.0()
      %str.0 : py.Value = py.strLit("after")
      %r.4 : py.Value = py.requireDefined(%call.0, "r", "UnboundLocalError", "cannot access local variable 'r' where it is not associated with a value") ^propagate.0()
      %s.2 : py.Value = py.requireDefined(%call.1, "s", "UnboundLocalError", "cannot access local variable 's' where it is not associated with a value") ^propagate.0()
      %tuple.2 : py.Value = py.mkTuple(%str.0, %r.4, %s.2)
      %kwargs.3 : py.Value = py.mkKwargs
      %call.2 : py.Value = py.call(%print.0, %tuple.2, %kwargs.3) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"#

/-- The module `text` reads to, its inlined module and the record. -/
private def stagedOf (text : String) :
    IO (Except String (Module Py.env Info × Module Py.env Info × Inline.Record)) := do
  match ← Module.read Py.env text "u.dyn" with
  | .error e => return .error (toString e)
  | .ok m => match Inline.stage m #[] with
    | .ok m' r => return .ok (m, m', r)
    | .refused rule _ msg => return .error s!"refused {rule}: {msg}"
    | .internal msg => return .error s!"internal: {msg}"

/-- The module `base` reads to, its inlined module and the record. -/
private def staged : IO (Except String (Module Py.env Info × Module Py.env Info × Inline.Record)) :=
  stagedOf base

private def mainN : Name := .str (.str .base "u") "main"

/-- The module with `main` changed by `f`. -/
private def onMain (f : Func Py.env Info → Func Py.env Info) (m : Module.Raw Py.env Info) :
    Module.Raw Py.env Info :=
  { m with funcs := m.funcs.map fun fn => if fn.name == mainN then f fn else fn }

/-- Whether `l` is `base.0` of `main` for the empty root, or else the copy of `root` of the
helper's `base.0`, which has another counter. -/
private def isLab (root base : String) (l : Label) : Bool :=
  if root.isEmpty then l == ⟨.num (.str .base base) 0⟩ else
  match l.name with
  | .num p _ => p == Splice.Name.under root (.str .base base)
  | _ => false

/-- The label of the block of `fn` that `isLab root base` names. -/
private def labIn (fn : Func Py.env Info) (root base : String) : Label :=
  ((fn.blocks.find? fun b => isLab root base b.label).map (·.label)).getD default

/-- Print whether the un-inlining check accepts the inlined module, changed by `f`, and the record,
changed by `g`. -/
private def tamper (f : Module.Raw Py.env Info → Module.Raw Py.env Info)
    (g : Inline.Record → Inline.Record := id) : IO Unit := do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    match Inline.check m (f m'.raw) (g r) #[] with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"rejected: {e}"

/-- info: inlined 2 helpers -/
#guard_msgs in #eval do
  match ← staged with
  | .ok (_, _, r) => IO.println s!"inlined {r.copies.size} helpers"
  | .error e => IO.println e

-- The result as it is.
/-- info: accepted -/
#guard_msgs in #eval tamper id

-- A copied instruction with another source range.
/-- info: rejected: the helper h, rebuilt from its copy, isn't the input's -/
#guard_msgs in #eval tamper <| onMain fun fn => { fn with blocks := fn.blocks.map fun b =>
  if (isLab "h" "entry" b.label) then
    { b with instrs := b.instrs.modify 0 fun i => match i with
      | .apply _ d r ta args succs regions => .apply {} d r ta args succs regions
      | .const _ d c => .const {} d c }
  else b }

-- The copy's entry block moved first in main's body, where it would be main's entry.
/-- info: rejected: the copy of h doesn't follow the block that jumps into it -/
#guard_msgs in #eval tamper <| onMain fun fn =>
  match fn.blocks.findIdx? (fun b => isLab "h" "entry" b.label) with
  | some k => match fn.blocks[k]? with
    | some b => { fn with blocks := #[b] ++ fn.blocks.eraseIdxIfInBounds k }
    | none => fn
  | none => fn

/-- `fn` with the block that `isLab root base` names changed by `f`. -/
private def onBlockOf (root base : String) (f : Block Py.env Info → Block Py.env Info)
    (fn : Func Py.env Info) : Func Py.env Info :=
  { fn with blocks := fn.blocks.map fun b => if isLab root base b.label then f b else b }

/-- `main` with the block that `isLab root base` names changed by `f`. -/
private def onBlock (root base : String) (f : Block Py.env Info → Block Py.env Info) :
    Module.Raw Py.env Info → Module.Raw Py.env Info :=
  onMain (onBlockOf root base f)

/-- The block's terminator with its successors changed by `f`. -/
private def onSuccs (f : Array Target.Raw → Array Target.Raw) (b : Block Py.env Info) :
    Block Py.env Info :=
  match b.term with
  | .apply info r ta args succs regions => { b with term := .apply info r ta args (f succs) regions }

-- A block of main that jumps into the middle of a copy.
/-- info: rejected: main, with its copies taken back, isn't the input's: the block entry.0 -/
#guard_msgs in #eval tamper <| onMain fun fn =>
  onBlockOf "" "entry" (onSuccs fun _ => #[⟨labIn fn "h" "start", #[]⟩]) fn

-- A copied instruction whose operand is a value of main (id 0) instead of its own.
/-- info: rejected: a copy of h uses a value that is not its own -/
#guard_msgs in #eval tamper <| onBlock "h" "join" fun b =>
  { b with instrs := b.instrs.map fun i => match i with
    | .apply info d r ta args succs regions =>
      if args.isEmpty then i else .apply info d r ta (args.set! 0 ⟨0⟩) succs regions
    | .const .. => i }

-- A return of the helper left as a return in its copy.
/-- info: rejected: a block of the copy of h returns -/
#guard_msgs in #eval tamper <| onBlock "h" "then" fun b =>
  match b.term with
  | .apply info _ _ _ #[k] _ => match k.args[0]? with
    | some v => { b with term := .ret info v }
    | none => b
  | _ => b

-- The continuation given another value of the copy than the returned one.
/-- info: rejected: a jump out of the copy of h passes another value -/
#guard_msgs in #eval tamper <| onBlock "h" "join" <| onSuccs fun ks =>
  ks.map fun k => { k with args := #[⟨63 + 1⟩] }

-- The error target given one more argument.
/-- info: rejected: an error return of the copy of h jumps elsewhere than the call's error target -/
#guard_msgs in #eval tamper <| onBlock "h" "propagate" <| onSuccs fun ks =>
  ks.map fun k => { k with args := #[⟨0⟩] ++ k.args }

-- The fold of the wrong tuple: the copy of h reads g's arguments.
/-- info: rejected: a copy of h uses a value that is not its own -/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let some c1 := r.copies[1]? | IO.println "no second copy"
    let some tg := c1.call.args[1]? | IO.println "no tuple"
    let some c0 := r.copies[0]? | IO.println "no first copy"
    let some th := c0.call.args[1]? | IO.println "no tuple"
    let swap (i : Instruction Py.env Info) : Instruction Py.env Info := match i with
      | .apply info d op ta args succs regions =>
        .apply info d op ta (args.map fun v => if v == th then tg else v) succs regions
      | .const .. => i
    let m'' := onBlock "h" "entry" (fun b => { b with instrs := b.instrs.map swap }) m'.raw
    match Inline.check m m'' r #[] with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"rejected: {e}"

-- An instruction of main dropped from the result and listed in the record as removed.
/-- info: rejected: a recorded instruction of main other than a load and its constants -/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let some mainIn := m.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == mainN)
      | IO.println "no main"
    let some start := mainIn.blocks.find? (fun (b : Block Py.env Info) => isLab "" "start" b.label)
      | IO.println "no block"
    let isPrint (i : Instruction Py.env Info) : Bool := match i with
      | .apply _ _ r .. => r.name == (Py.call.ref : InsnRef Py.env _).name
      | .const .. => false
    let calls : Array (Instruction Py.env Info × Nat) := start.instrs.zipIdx.filter fun p => isPrint p.1
    let some (_, pos) := calls.back? | IO.println "no print call"
    let some call := start.instrs[pos]? | IO.println "no print call"
    let m'' := onBlock "g" "return" (fun b =>
      { b with instrs := b.instrs.filter fun (i : Instruction Py.env Info) =>
        i.result.id != call.result.id }) m'.raw
    let r' := { r with copies := r.copies.modify 1 fun c =>
      { c with dropped := c.dropped.push ⟨start.label, pos, call⟩ } }
    match Inline.check m m'' r' #[] with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"rejected: {e}"

-- The two helpers swapped in the record.
/-- info: rejected: the recorded helpers are not the removed functions with the globals the input binds them to -/
#guard_msgs in #eval tamper id fun r =>
  { r with helpers := r.helpers.map fun (g, _) =>
    (g, if g == "h" then .str (.str .base "u") "g" else .str (.str .base "u") "h") }

-- A wrong offset in the record.
/-- info: rejected: the copy of h isn't laid out as the stage lays it out -/
#guard_msgs in #eval tamper id fun r =>
  { r with copies := r.copies.modify 0 fun c => { c with rename := { c.rename with offset := 64 } } }

/-- Print whether the un-inlining check accepts `m'` and `r` as `m` with its helpers inlined. -/
private def verdict (m : Module Py.env Info) (m' : Module.Raw Py.env Info) (r : Inline.Record) :
    IO Unit :=
  match Inline.check m m' r #[] with
  | .ok () => IO.println "accepted"
  | .error e => IO.println s!"rejected: {e}"

private def uN (s : String) : Name := .str (.str .base "u") s

private def isOp {isig : InsnSig Py.env} (op : InsnRef Py.env isig) (i : Instruction Py.env Info) :
    Bool :=
  match i with
  | .apply _ _ r .. => r.name == op.name
  | .const .. => false

-- The copies of h and g put at each other's call sites, with a record that says so: the check reads
-- which helper each global holds from the input, not from the record.
/-- info: rejected: the recorded helpers are not the removed functions with the globals the input binds them to -/
#guard_msgs in #eval do
  let swapped := ((base.replace "(@u.h, " "(@u.x, ").replace "(@u.g, " "(@u.h, ").replace "(@u.x, " "(@u.g, "
  match ← staged, ← stagedOf swapped with
  | .ok (m, _, r), .ok (_, m2', r2) => verdict m m2'.raw { r2 with stores := r.stores }
  | .error e, _ | _, .error e => IO.println e

-- main's own store into its global dropped from the module body and listed with the helpers'
-- definitions.
/-- info: rejected: a recorded instruction of the module body is not part of a helper's definition -/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let some bodyIn := m.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == uN "<module>")
      | IO.println "no body"
    let some blk := bodyIn.blocks.find? (fun (b : Block Py.env Info) => b.instrs.any (isOp Py.setItem.ref))
      | IO.println "no block"
    let some (store, pos) := (blk.instrs.zipIdx.filter fun (p : Instruction Py.env Info × Nat) =>
        isOp Py.setItem.ref p.1).back?
      | IO.println "no store"
    let drop (f : Func Py.env Info) : Func Py.env Info :=
      if f.name != uN "<module>" then f else
      { f with blocks := f.blocks.map fun (b : Block Py.env Info) =>
        { b with instrs := b.instrs.filter fun (i : Instruction Py.env Info) =>
          i.result.id != store.result.id } }
    verdict m { m'.raw with funcs := m'.raw.funcs.map drop }
      { r with stores := r.stores.push ⟨blk.label, pos, store⟩ }

-- A fold that maps another value of h than its bound arguments to the call's tuple.
/--
info: rejected: the fold of h maps other than the binding to the call's tuple
rejected: the fold of h drops other instructions than its binding and their operands
-/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let some c := r.copies[0]? | IO.println "no copy"
    let some t := c.call.args[1]? | IO.println "no tuple"
    let some hIn := m.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == uN "h") | IO.println "no h"
    let some e := hIn.blocks[0]? | IO.println "no entry"
    let some (und, pos) := e.instrs.zipIdx.find? (fun (p : Instruction Py.env Info × Nat) =>
        isOp Py.undef.ref p.1) | IO.println "no undef"
    let c' := { c with rename := { c.rename with
                         subst := ({} : Std.HashMap ValId ValId).insert und.result.id t } }
    verdict m m'.raw { r with copies := r.copies.set! 0 c' }
    -- The same instruction also listed among those that the fold drops.
    let c'' := { c' with fold := { c.fold with drop := c.fold.drop.push (pos, und) } }
    verdict m m'.raw { r with copies := r.copies.set! 0 c'' }

/-- Print whether the un-inlining check accepts the stage's result and record for `base` as the
inlining of `base` with `old` replaced by `new` in `h`'s entry block, of the same length and with
its operands in the same places, so that no source range and no value id moves. The record's fold of `h` takes
the instructions of that input's `h` with the same results, as a stage that let the change through
would record them. -/
private def forgedFold (old new : String) : IO Unit := do
  match ← staged, ← Module.read Py.env (base.replace old new) "u.dyn" with
  | .error e, _ => IO.println e
  | _, .error e => IO.println (toString e)
  | .ok (_, m', r), .ok mf =>
    let some hf := mf.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == uN "h") | IO.println "no h"
    let byId : Std.HashMap ValId (Instruction Py.env Info) :=
      hf.allBlocks.foldl (init := {}) fun acc b => b.instrs.foldl (init := acc) fun acc i =>
        acc.insert i.result.id i
    let copies := r.copies.map fun c =>
      if c.rename.root != "h" then c else
      { c with fold := { c.fold with drop := c.fold.drop.map fun (k, i) =>
        (k, byId.getD i.result.id i) } }
    verdict mf m'.raw { r with copies }

/-- The binding of `h` in `base`. -/
private def hBind : String :=
  "py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 0, 1, false, false, \"a\")"

-- The helper's half of the fold's preconditions, broken in the input's binding of h or in its
-- operands.
/-- info: rejected: the input breaks inline-helper-signature: u.h uses its raw arguments other than to bind them -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%a.1   , %kwargs.0, %defaults.0, \"h\", 0, 1, false, false, \"a\")"

/-- info: rejected: the input breaks inline-helper-signature: u.h uses its raw arguments other than to bind them -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%kwargs.0, %args.0, %defaults.0, \"h\", 0, 1, false, false, \"a\")"

/-- info: rejected: the input breaks inline-helper-signature: u.h has a *args parameter -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 0, 1, true,  false, \"a\")"

/-- info: rejected: the input breaks inline-helper-signature: u.h has a **kwargs parameter -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 0, 1, false, true , \"a\")"

/-- info: rejected: the input breaks inline-helper-signature: u.h has a keyword-only parameter -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 0, 0, false, false, \"a\")"

/-- info: rejected: the input breaks inline-helper-signature: a binding with inconsistent counts -/
#guard_msgs in #eval forgedFold hBind
  "py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 2, 1, false, false, \"a\")"

-- A default other than `py.undef`.
/-- info: rejected: the input breaks inline-helper-signature: u.h has a parameter with a default -/
#guard_msgs in #eval forgedFold "%a.1 : py.Value = py.undef(\"a\")" "%a.1 : py.Value = py.intLit(55)"

/-- Print whether the un-inlining check accepts the stage's result and record for `base` as the
inlining of `base` with each instruction of `h` changed by `f`, as `forgedFold` does, for changes
that move value ids in the text. -/
private def forgedH (f : Instruction Py.env Info → Instruction Py.env Info) : IO Unit := do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let onH (q : Func Py.env Info) : Func Py.env Info :=
      if q.name == uN "h" then { q with blocks := q.blocks.map fun b => { b with instrs := b.instrs.map f } }
      else q
    match ({ m.raw with funcs := m.raw.funcs.map onH } : Module.Raw Py.env Info).check with
    | .error names => IO.println s!"ill-formed: {names.size}"
    | .ok mf =>
      let some hf := mf.raw.funcs.find? (fun (q : Func Py.env Info) => q.name == uN "h") | IO.println "no h"
      let byId : Std.HashMap ValId (Instruction Py.env Info) :=
        hf.allBlocks.foldl (init := {}) fun acc b => b.instrs.foldl (init := acc) fun acc i =>
          acc.insert i.result.id i
      let copies := r.copies.map fun c =>
        if c.rename.root != "h" then c else
        { c with fold := { c.fold with drop := c.fold.drop.map fun (k, i) => (k, byId.getD i.result.id i) } }
      verdict mf m'.raw { r with copies }

/-- The operands of `h`'s binding in `base`, and the id of its defaults tuple. -/
private def hBindingOf : IO (Array ValId × ValId) := do
  let .ok m ← Module.read Py.env base "u.dyn" | return (#[], ⟨0⟩)
  let some hf := m.raw.funcs.find? (fun (q : Func Py.env Info) => q.name == uN "h") | return (#[], ⟨0⟩)
  let some e := hf.blocks[0]? | return (#[], ⟨0⟩)
  let some b := e.instrs.find? (isOp Py.bindArgs.ref) | return (#[], ⟨0⟩)
  let some d := e.instrs.find? (isOp Py.mkTuple.ref) | return (#[], ⟨0⟩)
  return (b.args, d.result.id)

-- The call's half: h binds two names, with two defaults, but main's call passes one argument. The
-- input raises TypeError there; the copy would not.
/-- info: rejected: the input breaks inline-helper-use: u.h is called with other than exactly its 2 positional arguments -/
#guard_msgs in #eval do
  let (bargs, dflt) ← hBindingOf
  let (some nPos, some name) := (bargs[5]?, bargs[8]?) | IO.println "no binding"
  forgedH fun i => match i with
    | .const info d (.int _) => if d.id == nPos then .const info d (.int 2) else i
    | .apply info d r ta args succs regs =>
      if isOp Py.bindArgs.ref i then .apply info d r ta (args.push name) succs regs
      else if d.id == dflt then .apply info d r ta (args ++ args) succs regs
      else i
    | .const .. => i

-- A defaults tuple with no entry for the name.
/-- info: rejected: the input breaks inline-helper-signature: u.h's defaults don't have one entry per name -/
#guard_msgs in #eval do
  let (_, dflt) ← hBindingOf
  forgedH fun i => match i with
    | .apply info d r ta _ succs regs => if d.id == dflt then .apply info d r ta #[] succs regs else i
    | .const .. => i

-- The call's half: main writes a keyword into the dict that it passes to h's call. The input
-- raises TypeError there (two values for a); the copy would not. The result and the record are
-- those of the same input with the keyword written into a dict of its own.
/-- info: rejected: the input breaks inline-helper-use: u.h is called with keywords -/
#guard_msgs in #eval do
  let call := "      %call.0 : py.Value = py.call(%h.0, %tuple.0, %kwargs.1) ^propagate.0()\n"
  let own := base.replace call ("      %kwargs.9 : py.Value = py.mkKwargs\n" ++
    "      %str.9 : py.Value = py.strLit(\"a\")\n" ++
    "      %set.9 : base.Unit = py.dictSet(%kwargs.9, %str.9, %int.1) ^propagate.0()\n" ++ call)
  let shared := own.replace "py.dictSet(%kwargs.9" "py.dictSet(%kwargs.1"
  match ← stagedOf own, ← Module.read Py.env shared "u.dyn" with
  | .error e, _ => IO.println e
  | _, .error e => IO.println (toString e)
  | .ok (_, m', r), .ok (mIn : Module Py.env Info) =>
    let some mainIn := mIn.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == mainN) | IO.println "no main"
    let byId : Std.HashMap ValId (Instruction Py.env Info) :=
      mainIn.allBlocks.foldl (init := {}) fun acc (b : Block Py.env Info) =>
        b.instrs.foldl (init := acc) fun acc (i : Instruction Py.env Info) => acc.insert i.result.id i
    let forged := onMain (fun fn => { fn with blocks := fn.blocks.map fun (b : Block Py.env Info) =>
      { b with instrs := b.instrs.map fun i =>
        if isOp Py.dictSet.ref i then byId.getD i.result.id i else i } }) m'.raw
    verdict mIn forged r

/-- The module body `body` without the helpers' definitions, and those definitions as the record
keeps them, at their places in `body`: each code pointer of `h` or `g`, its closure, the key, the
store, and the constants that only they use. -/
private def withoutDefs (body : Func Py.env Info) :
    Func Py.env Info × Array (Splice.Dropped Py.env Info) := Id.run do
  let bx := FuncIndex.ofFunc body
  let all : Array (Instruction Py.env Info) := body.blocks.foldl (init := #[]) fun acc b => acc ++ b.instrs
  let codes := (all.filter fun i => match i with
    | .const _ _ (.func t) => t == uN "h" || t == uN "g"
    | _ => false).map (·.result.id)
  let clos := (all.filter fun i =>
    isOp Py.mkClosure.ref i && (i.args[0]?.map codes.contains).getD false).map (·.result.id)
  let stores := all.filter fun i => isOp Py.setItem.ref i && (i.args[2]?.map clos.contains).getD false
  let keys := stores.filterMap (·.args[1]?)
  let core : Std.HashSet ValId := (codes ++ clos ++ keys ++ stores.map (·.result.id)).foldl (·.insert ·) {}
  let mut usedBy : Std.HashMap ValId Nat := {}
  for i in all do
    if core.contains i.result.id then
      for a in i.args do usedBy := usedBy.insert a (usedBy.getD a 0 + 1)
  let mut removed := core
  for i in all do
    if let .const .. := i then
      let n := bx.useCount i.result.id
      if !core.contains i.result.id && n > 0 && usedBy.getD i.result.id 0 == n then
        removed := removed.insert i.result.id
  let mut dropped : Array (Splice.Dropped Py.env Info) := #[]
  let mut blocks := body.blocks
  for (b, j) in body.blocks.zipIdx do
    let mut instrs : Array (Instruction Py.env Info) := #[]
    for (i, k) in b.instrs.zipIdx do
      if removed.contains i.result.id then dropped := dropped.push ⟨b.label, k, i⟩
      else instrs := instrs.push i
    blocks := blocks.set! j { b with instrs }
  return ({ body with blocks }, dropped)

-- The stage's order condition, broken in the input: h is defined after the module body calls
-- main, so the input raises NameError. The result is `base`'s, with that input's module body
-- without the definitions, and the record keeps them at their places in that input; without the
-- order condition, the check would accept it, and the result runs h.
/-- info: rejected: the input breaks inline-helper-def: code runs between the definition of main and a helper's -/
#guard_msgs in #eval do
  let hDef := "      %clo.0 : py.Value = py.mkClosure[[]](@u.h, \"h\", \"u\")\n" ++
    "      %h.key.0 : py.Value = py.strLit(\"h\")\n" ++
    "      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()\n"
  let mainCall := "      %call.0 : py.Value = py.call(%main.0, %tuple.0, %kwargs.0) ^propagate.0()\n"
  match ← staged, ← Module.read Py.env ((base.replace hDef "").replace mainCall (mainCall ++ hDef)) "u.dyn" with
  | .error e, _ => IO.println e
  | _, .error e => IO.println (toString e)
  | .ok (_, m', r), .ok (mIn : Module Py.env Info) =>
    let some bodyIn := mIn.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == uN "<module>")
      | IO.println "no module body"
    let (body', stores) := withoutDefs bodyIn
    let swap (f : Func Py.env Info) : Func Py.env Info := if f.name == uN "<module>" then body' else f
    let forged : Module.Raw Py.env Info := { m'.raw with funcs := m'.raw.funcs.map swap }
    verdict mIn forged { r with stores }

-- The qualname of h's binding read from a cell rather than given by a constant: the fold would
-- drop the read.
/-- info: refused inline-helper-signature: u.h's binding names the function or a parameter by other than a constant -/
#guard_msgs in #eval do
  let bind := "      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"h\", 0, 1, false, false, \"a\") ^propagate.0()"
  match ← stagedOf (base.replace bind ("      %s.9 : base.String = const \"h\"\n" ++
      "      %c.9 : base.Ref(base.String) = base.refNew[base.String](%s.9)\n" ++
      "      %q.9 : base.String = base.refGet[base.String](%c.9)\n" ++
      "      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, %q.9, 0, 1, false, false, \"a\") ^propagate.0()")) with
  | .ok (_, _, r) => IO.println s!"inlined {r.copies.size}"
  | .error e => IO.println e

/-- A script whose helper `h` returns 5, called once from `main`, whose block `after.0` comes before
the call's block and is its jump's target. -/
private def contBase : String := r#"module u {
  func @|u.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %globals.0 : py.Value = py.moduleDict("u")
      %clo.0 : py.Value = py.mkClosure[[]](@u.h, "h", "u")
      %h.key.0 : py.Value = py.strLit("h")
      %set.0 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()
      %clo.2 : py.Value = py.mkClosure[[]](@u.main, "main", "u")
      %main.key.0 : py.Value = py.strLit("main")
      %set.2 : base.Unit = py.setItem(%globals.0, %main.key.0, %clo.2) ^propagate.0()
      %main.0 : py.Value = py.loadGlobal("u", "main") ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple
      %kwargs.0 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%main.0, %tuple.0, %kwargs.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.h(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %defaults.0 : py.Value = py.mkTuple
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "h", 0, 0, false, false) ^propagate.0()
      jump ^start.0()
    start.0():
      %int.0 : py.Value = py.intLit(5)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%int.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %defaults.0 : py.Value = py.mkTuple
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "main", 0, 0, false, false) ^propagate.0()
      jump ^start.0()
    after.0(%v.0 : py.Value):
      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%ret.1)
    start.0():
      %h.0 : py.Value = py.loadGlobal("u", "h") ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple
      %kwargs.1 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%h.0, %tuple.0, %kwargs.1) ^propagate.0()
      %print.0 : py.Value = py.loadGlobal("u", "print") ^propagate.0()
      %tuple.1 : py.Value = py.mkTuple(%call.0)
      %kwargs.2 : py.Value = py.mkKwargs
      %call.1 : py.Value = py.call(%print.0, %tuple.1, %kwargs.2) ^propagate.0()
      jump ^after.0(%call.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"#

/-- The block `b` with every target `old` replaced by `new`. -/
private def retarget (old new : Label) (b : Block Py.env Info) : Block Py.env Info :=
  let t (k : Target.Raw) : Target.Raw := if k.label == old then ⟨new, k.args⟩ else k
  { b with
    instrs := b.instrs.map fun i => match i with
      | .apply info d op ta args succs regions => .apply info d op ta args (succs.map t) regions
      | .const .. => i,
    term := match b.term with
      | .apply info op ta args succs regions => .apply info op ta args (succs.map t) regions }

-- A default's `py.undef` named by a value read from a cell rather than by a constant: the fold
-- would drop the read.
/-- info: refused inline-helper-signature: u.h's defaults name a parameter by other than a constant -/
#guard_msgs in #eval do
  match ← stagedOf (base.replace "      %a.1 : py.Value = py.undef(\"a\")\n"
      ("      %s.9 : base.String = const \"a\"\n" ++
      "      %c.9 : base.Ref(base.String) = base.refNew[base.String](%s.9)\n" ++
      "      %q.9 : base.String = base.refGet[base.String](%c.9)\n" ++
      "      %a.1 : py.Value = py.undef(%q.9)\n")) with
  | .ok (_, _, r) => IO.println s!"inlined {r.copies.size}"
  | .error e => IO.println e

-- The copy's continuation in the record, other than the stage's. First, the continuation dropped
-- from the result and recorded as pruned under `after.0`'s label, and the copy's return sent to
-- `after.0`: the print after the call never runs. Second, the continuation renamed to `after.0`,
-- and `after.0` recorded as a pruned block of main: the call's block enters the copy's continuation
-- again.
/--
info: rejected: the copy of h isn't laid out as the stage lays it out
rejected: the copy of h isn't laid out as the stage lays it out
-/
#guard_msgs in #eval do
  match ← stagedOf contBase with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let some c := r.copies[0]? | IO.println "no copy"
    let some mainIn := m.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == mainN) | IO.println "no main"
    let some mainOut := m'.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == mainN) | IO.println "no main"
    let after : Label := ⟨.num (.str .base "after") 0⟩
    let isL (l : Label) (b : Block Py.env Info) : Bool := b.label == l
    let some pIdx := mainIn.blocks.findIdx? (isL after) | IO.println "no after.0"
    let some pBlk := mainIn.blocks[pIdx]? | IO.println "no after.0"
    let some kBlk := mainOut.blocks.find? (isL c.cont) | IO.println "no continuation"
    let pruned := { mainOut with blocks := (mainOut.blocks.filter (!isL c.cont ·)).map (retarget c.cont after) }
    verdict m (onMain (fun _ => pruned) m'.raw)
      { r with copies := r.copies.set! 0 { c with cont := after, prunedCont := some { kBlk with label := after } } }
    let rename (b : Block Py.env Info) : Block Py.env Info :=
      let b := retarget c.cont after b
      if b.label == c.cont then { b with label := after } else b
    let renamed := { mainOut with blocks := (mainOut.blocks.filter (!isL after ·)).map rename }
    verdict m (onMain (fun _ => renamed) m'.raw)
      { r with copies := r.copies.set! 0 { c with cont := after, prunedHost := c.prunedHost.push (pIdx, pBlk) } }

-- main named as a helper, and a result with the module body only.
/-- info: rejected: the module body or main is missing from the input or the result -/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    verdict m { m'.raw with funcs := m'.raw.funcs.filter fun (f : Func Py.env Info) => f.name == uN "<module>" }
      { r with helpers := r.helpers.push ("main", uN "main") }

/-- A module whose helper `h` returns the value of a block parameter. -/
private def joinedReturn : String :=
  base.replace "      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
      ret(%ret.1)" "      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
      jump ^done.0(%ret.1)
    done.0(%ret.2 : base.Except(py.Value, py.Value)):
      ret(%ret.2)"

-- The stage refuses a helper whose return it can't make a jump.
/-- info: refused inline-helper-return: a return of the helper that the pass doesn't cover -/
#guard_msgs in #eval do
  match ← stagedOf joinedReturn with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

/-- A module whose helper `h` has an attribute. -/
private def withAttr : String :=
  base.replace "  func @u.h(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
" "  func @u.h(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    #[py.note = 1]

"

-- The stage refuses a helper with an attribute other than the loops one.
/-- info: refused inline-helper-signature: u.h has attributes -/
#guard_msgs in #eval do
  match ← stagedOf withAttr with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

/-- A module whose `main` reads the helper's global only in its contract. -/
private def contractRead : String := r#"module u {
  func @|u.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %globals.0 : py.Value = py.moduleDict("u")
      %clo.0 : py.Value = py.mkClosure[[]](@u.h, "h", "u")
      %h.key.0 : py.Value = py.strLit("h")
      %set.0 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()
      %clo.1 : py.Value = py.mkClosure[[]](@u.main, "main", "u")
      %main.key.0 : py.Value = py.strLit("main")
      %set.1 : base.Unit = py.setItem(%globals.0, %main.key.0, %clo.1) ^propagate.0()
      %main.0 : py.Value = py.loadGlobal("u", "main") ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple
      %kwargs.0 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%main.0, %tuple.0, %kwargs.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.h(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %defaults.0 : py.Value = py.mkTuple
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "h", 0, 0, false, false) ^propagate.0()
      %int.0 : py.Value = py.intLit(1)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%int.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @u.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)
    requires {
      pre.0():
        %h.0 : py.Value = py.loadGlobal("u", "h") ^fail.0()
        %ok.0 : base.Bool = py.truthy(%h.0) ^fail.0()
        ret(%ok.0)
      fail.0(%e.0 : py.Value):
        ret(false)
    }
  {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %defaults.0 : py.Value = py.mkTuple
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "main", 0, 0, false, false) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"#

-- The stage refuses a helper whose global main reads in its contract.
/-- info: refused inline-helper-use: u.h is read in main's contract -/
#guard_msgs in #eval do
  match ← stagedOf contractRead with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

-- Two copies with one root, the second copy's labels renamed with it.
/-- info: rejected: the copy of g has the root h, whose names another copy or main uses -/
#guard_msgs in #eval tamper id fun r =>
  { r with copies := r.copies.modify 1 fun c =>
    let rn := { c.rename with root := "h" }
    { c with rename := rn, entry := rn.label ⟨.num (.str .base "entry") 0⟩, cont := rn.cont } }

-- A global of the result named by a value that is not a constant: main's parameter.
/-- info: rejected: u.main names a module or a global that no constant names -/
#guard_msgs in #eval tamper <| onMain fun fn => match fn.params[0]? with
  | none => fn
  | some p => { fn with blocks := fn.blocks.map fun (b : Block Py.env Info) =>
    { b with instrs := b.instrs.map fun (i : Instruction Py.env Info) => match i with
      | .apply info d r ta args succs regions =>
        if isOp Py.loadGlobal.ref i then .apply info d r ta (args.set! 1 p.id) succs regions else i
      | .const .. => i } }

/-- A module whose `main` calls `h` a second time, through a global whose name is not a constant. -/
private def nonConstName : String :=
  base.replace "      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
" "      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
      %nm.9 : base.String = const \"h\"
      jump ^s.9(%nm.9)
    s.9(%n.9 : base.String):
      %h.9 : py.Value = py.loadGlobal(\"u\", %n.9) ^propagate.0()
      %t.9 : py.Value = py.mkTuple(%int.0)
      %k.9 : py.Value = py.mkKwargs
      %c.9 : py.Value = py.call(%h.9, %t.9, %k.9) ^propagate.0()
"

-- The stage refuses a global that no constant names: it can't tell which helper it reads.
/-- info: refused inline-self-module: a module or a global that no constant names -/
#guard_msgs in #eval do
  match ← stagedOf nonConstName with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

/-- Print the stage's outcome on `text`: the number of inlined helpers, or the refusal. -/
private def stageOutcome (text : String) : IO Unit := do
  match ← stagedOf text with
  | .ok (_, _, r) => IO.println s!"inlined {r.copies.size}"
  | .error e => IO.println e

/-- `base` with `instrs` in the module body, after `main`'s call. -/
private def afterCall (instrs : String) : String :=
  base.replace "      %none.1 : py.Value = py.noneLit\n" (instrs ++ "      %none.1 : py.Value = py.noneLit\n")

-- The module's dict used other than as the dict of a dict operation.
/-- info: refused inline-module-dict: a use of the module's dict that is not the dict of a py.setItem, py.delItem, py.getItem or py.getOptionalItem -/
#guard_msgs in #eval stageOutcome (afterCall "      %t.9 : py.Value = py.mkTuple(%globals.0)\n")

-- A claim on the module's dict itself, as a value or as the object of an item, is such a use too:
-- inlining removes a helper's store into the dict, which changes the states that the claim covers.
/--
info: refused inline-module-dict: a use of the module's dict that is not the dict of a py.setItem, py.delItem, py.getItem or py.getOptionalItem
refused inline-module-dict: a use of the module's dict that is not the dict of a py.setItem, py.delItem, py.getItem or py.getOptionalItem
-/
#guard_msgs in #eval do
  stageOutcome (afterCall "      %d.9 : base.Unit = base.declareValue[py.Value](%globals.0, \"dict[str, int]\")\n")
  stageOutcome (afterCall
    ("      %k.9 : py.Value = py.strLit(\"x\")\n" ++
     "      %d.9 : base.Unit = py.declareSubscript(%globals.0, %k.9, \"int\")\n"))

-- A deletion of h's global after main's call.
/-- info: refused inline-helper-rebound: the global h of u.h is deleted -/
#guard_msgs in #eval stageOutcome (afterCall
  ("      %k.9 : py.Value = py.strLit(\"h\")\n" ++
   "      %d.9 : base.Unit = py.delItem(%globals.0, %k.9) ^propagate.0()\n"))

-- A second write of g's global.
/-- info: refused inline-helper-rebound: the global g of u.g is written more than once -/
#guard_msgs in #eval stageOutcome (afterCall
  ("      %k.9 : py.Value = py.strLit(\"g\")\n" ++
   "      %s.9 : base.Unit = py.setItem(%globals.0, %k.9, %none.0) ^propagate.0()\n"))

-- A read of h's global through the module's dict.
/-- info: refused inline-helper-use: u.h is read through the module's dict -/
#guard_msgs in #eval stageOutcome (afterCall
  ("      %k.9 : py.Value = py.strLit(\"h\")\n" ++
   "      %n.9 : py.Value = py.undef(\"h\")\n" ++
   "      %r.9 : py.Value = py.getOptionalItem(%globals.0, %k.9, %n.9) ^propagate.0()\n"))

-- A read of main's global through the module's dict.
/-- info: refused inline-main-use: main is read through the module's dict -/
#guard_msgs in #eval stageOutcome (afterCall
  ("      %k.9 : py.Value = py.strLit(\"main\")\n" ++
   "      %r.9 : py.Value = py.getItem(%globals.0, %k.9) ^propagate.0()\n"))

-- h's store with another error target than main's.
/-- info: refused inline-helper-def: the helper h is stored with another error target than main -/
#guard_msgs in #eval stageOutcome ((base.replace
  "      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()"
  "      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^other.0()").replace
  "    propagate.0(%exc.0 : py.Value):\n      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)\n      ret(%exc.1)\n  }\n  func @u.h("
  ("    propagate.0(%exc.0 : py.Value):\n      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)\n      ret(%exc.1)\n" ++
   "    other.0(%exc.2 : py.Value):\n      %exc.3 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.2)\n      ret(%exc.3)\n  }\n  func @u.h("))

-- A use of the result of h's store.
/-- info: refused inline-helper-def: the store of u.h has a use -/
#guard_msgs in #eval stageOutcome (base.replace
  "      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()\n"
  ("      %set.2 : base.Unit = py.setItem(%globals.0, %h.key.0, %clo.0) ^propagate.0()\n" ++
   "      %u.9 : base.Ref(base.Unit) = base.refNew[base.Unit](%set.2)\n"))

-- A write of another global between the definitions of h and g.
/-- info: inlined 2 -/
#guard_msgs in #eval stageOutcome (base.replace
  "      %clo.1 : py.Value = py.mkClosure[[]](@u.g, \"g\", \"u\")\n"
  ("      %k.9 : py.Value = py.strLit(\"x\")\n" ++
   "      %s.9 : base.Unit = py.setItem(%globals.0, %k.9, %none.0) ^propagate.0()\n" ++
   "      %clo.1 : py.Value = py.mkClosure[[]](@u.g, \"g\", \"u\")\n"))

/-- `base` with a second lookup of the module's dict, before `h`'s definition, that the stores of
the globals `keys` use instead of the first one. -/
private def secondDict (keys : List String) : String :=
  keys.foldl (init := base.replace
      "      %clo.0 : py.Value = py.mkClosure[[]](@u.h, \"h\", \"u\")\n"
      ("      %globals.9 : py.Value = py.moduleDict(\"u\")\n" ++
       "      %clo.0 : py.Value = py.mkClosure[[]](@u.h, \"h\", \"u\")\n"))
    fun t k => t.replace s!"py.setItem(%globals.0, %{k}.key.0" s!"py.setItem(%globals.9, %{k}.key.0"

/-- Print the stage's outcome on `text`, and the number of the instructions `op` in the inlined
module's body. -/
private def countAfter {isig : InsnSig Py.env} (op : InsnRef Py.env isig) (text : String) : IO Unit := do
  match ← stagedOf text with
  | .error e => IO.println e
  | .ok (_, m', r) =>
    let body := m'.raw.funcs.find? fun (f : Func Py.env Info) => f.name == uN "<module>"
    let n := (body.map fun f => f.allBlocks.foldl (init := 0) fun n b =>
      n + (b.instrs.filter (isOp op)).size).getD 0
    IO.println s!"inlined {r.copies.size}; {n} in the body"

-- A second lookup of the module's dict that only h's store uses: the body keeps both lookups.
/-- info: inlined 2; 2 in the body -/
#guard_msgs in #eval countAfter Py.moduleDict.ref (secondDict ["h"])

-- The same lookup used by the stores of h and g.
/-- info: inlined 2; 2 in the body -/
#guard_msgs in #eval countAfter Py.moduleDict.ref (secondDict ["h", "g"])

/-- `base` with `h`'s closure named by a value that `base.refGet` reads from a cell that nothing
else uses. -/
private def computedName : String :=
  base.replace "      %clo.0 : py.Value = py.mkClosure[[]](@u.h, \"h\", \"u\")\n"
    ("      %s.9 : base.String = const \"h\"\n" ++
     "      %r.9 : base.Ref(base.String) = base.refNew[base.String](%s.9)\n" ++
     "      %n.9 : base.String = base.refGet[base.String](%r.9)\n" ++
     "      %clo.0 : py.Value = py.mkClosure[[]](@u.h, %n.9, \"u\")\n")

-- That closure: the body keeps the read of the cell.
/-- info: inlined 2; 1 in the body -/
#guard_msgs in #eval countAfter (Base.refGet.ref (e := Py.env)) computedName

/-- `base` with the instruction `insn` after `main`'s call of `g`. -/
private def withInsn (insn : String) : String :=
  base.replace "      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
" s!"      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
      {insn}
"

-- The stage refuses a script that imports its own module, or a module inside it, such as `u.sub`,
-- since an import of `u.sub` imports `u` first. A module whose name only starts with `u` is
-- another module.
/--
info: refused inline-self-module: the script names its own module
refused inline-self-module: the script names a module inside its own module
refused inline-self-module: the script names a module inside its own module
inlined
-/
#guard_msgs in #eval do
  for insn in ["%v.9 : py.Value = py.importModule(\"u\") ^propagate.0()",
      "%v.9 : py.Value = py.importModule(\"u.sub\") ^propagate.0()",
      "%v.9 : py.Value = py.importFrom(\"u.sub\", \"x\") ^propagate.0()",
      "%v.9 : py.Value = py.importModule(\"uu\") ^propagate.0()"] do
    match ← stagedOf (withInsn insn) with
    | .ok _ => IO.println "inlined"
    | .error e => IO.println e

/-- `base` with the claim `claim` after `main`'s call of `g`, where the block parameter `%n.9`
holds the string "h", which no constant gives there: a `py.declareGlobal` of a global, a
`py.declareAttr` of an attribute or a `py.declareSubscript` of an item named by `%n.9`. -/
private def nonConstClaim (claim : String) : String :=
  base.replace "      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
" s!"      %call.1 : py.Value = py.call(%g.0, %tuple.1, %kwargs.2) ^propagate.0()
      %nm.9 : base.String = const \"h\"
      jump ^s.9(%nm.9)
    s.9(%n.9 : base.String):
      {claim}
"

-- The stage refuses a claim whose global, attribute or item key no constant names: it can't tell
-- whether it claims a helper's global.
/--
info: refused inline-self-module: a module or a global that no constant names
refused inline-self-module: a claim on an attribute that no constant names
refused inline-helper-use: u.h may be claimed by a declaration of an item whose key is neither a literal nor a slice
-/
#guard_msgs in #eval do
  for claim in ["%d.9 : base.Unit = py.declareGlobal(\"u\", %n.9, \"int\")",
      "%d.9 : base.Unit = py.declareAttr(%int.0, %n.9, \"int\")",
      "%k.9 : py.Value = py.strLit(%n.9)
      %d.9 : base.Unit = py.declareSubscript(%int.0, %k.9, \"int\")"] do
    match ← stagedOf (nonConstClaim claim) with
    | .ok _ => IO.println "inlined"
    | .error e => IO.println e

/-- `base` with a ghost whose initializer claims `h`, the helper's global. -/
private def ghostClaim : String :=
  base.replace "module u {
" "module u {
  ghost @u.gh : base.Int = {
    init.0():
      %d.0 : base.Unit = py.declareGlobal(\"u\", \"h\", \"int\")
      ret(0)
  } invariant {
    inv.0(%v.0 : base.Int):
      ret(true)
  }
"

-- The stage refuses a module that declares a ghost: it reads only the module's functions, so it
-- would miss the ghost's claim on `h` and remove the store that the claim covers.
/-- info: refused inline-self-module: the module declares a ghost -/
#guard_msgs in #eval do
  match ← stagedOf ghostClaim with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

/-! ## The other modules of the program

A claim in another module of the program, such as the model of a module that the script imports,
covers the script's globals as a claim in the script does, so the stage reads the other modules too.
`model` and `bodyModel` make such a module, `c`. -/

/-- A model module `name` whose extern function has a `requires` clause whose entry block holds
`lines` (each indented by eight spaces) and returns `true` from its last block; with `fail`, the
clause also has the block `fail.0`, which returns `false`. -/
private def model (lines : String) (fail : Bool := false) (name : String := "c") : String :=
  "module " ++ name ++ " {
  extern func @" ++ name ++ ".f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)
    requires \"c\" {
      pre.0():
" ++ lines ++ "        ret(true)
" ++ (if fail then "      fail.0(%e.0 : py.Value):
        ret(false)
" else "") ++ "    }
}"

/-- A model module `c` whose module body runs `lines` (each indented by six spaces), and whose
other functions are `funcs`; with `propagate`, the body also has the block `propagate.0`, which
returns the exception. -/
private def bodyModel (lines : String) (funcs : String := "") (propagate : Bool := false) : String :=
  "module c {
  func @|c.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
" ++ lines ++ "      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
" ++ (if propagate then "    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
" else "") ++ "  }
" ++ funcs ++ "}"

/-- The module that `text` reads to, named `file` in messages. -/
private def readText (text file : String) : IO (Module Py.env Info) := do
  match ← Module.read Py.env text file with
  | .error e => throw (IO.userError s!"{file}: {e}")
  | .ok m => return m

/-- What the stage gives on `script` (`base` by default) with the other modules that `others` read
to: "inlined", or the refusal; `helpers` names the helpers, or none for `Inline.stage`. -/
private def withOthers (others : List String) (helpers : Option (Array Name) := none)
    (script : String := base) : IO String := do
  let ms ← others.toArray.mapM (readText · "c.dyn")
  let m ← readText script "u.dyn"
  let out := match helpers with
    | some hs => Inline.stageWith m hs ms
    | none => Inline.stage m ms
  match out with
  | .ok .. => return "inlined"
  | .refused rule _ msg => return s!"refused {rule}: {msg}"
  | .internal msg => return s!"internal: {msg}"

-- A claim of the other module on an attribute or an item named `h` may cover `u.h`, and so may one
-- that may name any attribute or item; claims on `c`'s own `h` and on the attribute `x` don't
-- matter. Any `py.declareGlobal` of `u` names the script's module, which the next test covers.
/--
info: refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
inlined
inlined
refused inline-helper-use: u.h may be claimed or read by the module c, which holds a declaration of an item whose key is neither a literal nor a slice
refused inline-helper-use: u.h may be claimed or read by the module c, which holds a declaration of an attribute that no constant names
-/
#guard_msgs in #eval do
  for lines in ["        %d.0 : base.Unit = py.declareAttr(%args.0, \"h\", \"int\")\n",
      "        %k.0 : py.Value = py.strLit(\"h\")
        %d.0 : base.Unit = py.declareSubscript(%args.0, %k.0, \"int\")\n",
      "        %d.0 : base.Unit = py.declareGlobal(\"c\", \"h\", \"int\")\n",
      "        %d.0 : base.Unit = py.declareAttr(%args.0, \"x\", \"int\")\n",
      "        %d.0 : base.Unit = py.declareSubscript(%args.0, %args.0, \"int\")\n",
      "        %s.0 : base.String = const \"h\"
        jump ^pre.1(%s.0)
      pre.1(%s.1 : base.String):
        %d.0 : base.Unit = py.declareAttr(%args.0, %s.1, \"int\")\n"] do
    IO.println (← withOthers [model lines])

/-- A model module `c` whose module body imports `u`. -/
private def importU : String :=
  bodyModel "      %v.0 : py.Value = py.importModule(\"u\") ^propagate.0()\n" (propagate := true)

-- An instruction of the other module that names the script's module may claim, read or write a
-- helper's global, whichever global it names: a claim on `u.h` or `u.main`, the module's dict, a load,
-- an import from `u`, a qualified reference, a class of `u`, an import of `u` and a closure whose
-- globals are `u`'s. So may one whose module no constant gives. One that names `c`'s own global
-- doesn't matter.
/--
info: refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names a module that no constant gives
inlined
-/
#guard_msgs in #eval do
  let texts := [("        %d.0 : base.Unit = py.declareGlobal(\"u\", \"h\", \"int\")\n", false),
      ("        %d.0 : base.Unit = py.declareGlobal(\"u\", \"main\", \"int\")\n", false),
      ("        %c.0 : py.Value = py.moduleDict(\"u\")\n", false),
      ("        %v.0 : py.Value = py.loadGlobal(\"u\", \"h\") ^fail.0()\n", true),
      ("        %v.0 : py.Value = py.stdClass(\"u\", \"C\")\n", false)].map fun (l, f) => model l f
  let k := "  func @c.k(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
  }
"
  let texts := texts ++ [importU,
      bodyModel "      %v.0 : py.Value = py.importFrom(\"u\", \"h\") ^propagate.0()\n" (propagate := true),
      bodyModel "      %v.0 : py.Value = py.qualifiedRef(\"u\", \"h\") ^propagate.0()\n" (propagate := true),
      bodyModel "      %clo.0 : py.Value = py.mkClosure[[]](@c.k, \"k\", \"u\")\n" k,
      model "        %s.0 : base.String = const \"u\"
        jump ^pre.1(%s.0)
      pre.1(%s.1 : base.String):
        %c.0 : py.Value = py.moduleDict(%s.1)\n",
      model "        %v.0 : py.Value = py.loadGlobal(\"c\", \"h\") ^fail.0()\n" true]
  for text in texts do
    IO.println (← withOthers [text])

-- An import of a module inside the script's module, such as `u.sub`, imports `u` first. A module
-- whose name only starts with `u`, such as `uu`, is another module.
/--
info: refused inline-helper-use: u.h may be claimed or read by the module c, which names a module inside the script's module
refused inline-helper-use: u.h may be claimed or read by the module c, which names a module inside the script's module
inlined
-/
#guard_msgs in #eval do
  for line in ["      %v.0 : py.Value = py.importModule(\"u.sub\") ^propagate.0()\n",
      "      %v.0 : py.Value = py.importFrom(\"u.sub\", \"x\") ^propagate.0()\n",
      "      %v.0 : py.Value = py.importModule(\"uu\") ^propagate.0()\n"] do
    IO.println (← withOthers [bodyModel line (propagate := true)])

/-- `base` with its module named `__main__`, as the pipeline names the script. -/
private def mainBase : String :=
  ((base.replace "module u {" "module __main__ {").replace "@|u.<module>|" "@|__main__.<module>|"
    |>.replace "@u." "@__main__.").replace "\"u\"" "\"__main__\""

-- With the script named `__main__`, a model's `import __main__` names the script's module.
/--
info: refused inline-helper-use: __main__.h may be claimed or read by the module c, which names the script's module
-/
#guard_msgs in #eval do
  IO.println (← withOthers [bodyModel "      %v.0 : py.Value = py.importModule(\"__main__\") ^propagate.0()\n"
    (propagate := true)] (script := mainBase))

/-- The claim on the attribute `h` of the value `%x.9`, as lines of a block indented by `indent`. -/
private def attrClaim (indent : String) : String :=
  indent ++ "%x.9 : py.Value = py.intLit(1)\n" ++ indent ++
    "%d.9 : base.Unit = py.declareAttr(%x.9, \"h\", \"int\")\n"

/-- A model module `c` that holds `attrClaim` in another place than a `requires` clause's entry
block: a free `ensures` clause, a `writes` frame, the body of a `py.allIn` in a `requires` clause,
or its module body; and one that declares a ghost. -/
private def placed : List String := [
  "module c {
  extern func @c.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)
    free ensures \"c\" {
      post.0(%r.0 : base.Except(py.Value, py.Value)):
" ++ attrClaim "        " ++ "        ret(true)
    }
}",
  "module c {
  extern func @c.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)
    writes({
      loc.0():
" ++ attrClaim "        " ++ "        %l.0 : base.Loc = py.instanceState
        ret(%l.0)
    })
}",
  model ("        %ok.0 : base.Bool = py.allIn(%args.0) ^fail.0() {
          body.0(%item.0 : py.Value):
" ++ attrClaim "            " ++ "            %res.0 : base.Except(py.Value, base.Bool) = base.ok[py.Value, base.Bool](true)
            ret(%res.0)
        }
") true,
  bodyModel (attrClaim "      "),
  "module c {
  ghost @c.gh : base.Int = {
    init.0():
      ret(0)
  } invariant {
    inv.0(%v.0 : base.Int):
      ret(true)
  }
}"]

-- The stage reads every block of every function of the other module, its contract's included, at
-- any depth, and refuses a module that declares a ghost, whose code it doesn't read.
/--
info: refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
refused inline-helper-use: u.h may be claimed or read by the module c, which declares a ghost
-/
#guard_msgs in #eval do
  for text in placed do
    IO.println (← withOthers [text])

-- With two other modules, the claim of the second counts, and the message names its module.
-- The refusal is per helper: the stage still inlines `g` alone, and refuses nothing when there is
-- no helper to inline, whatever the other modules hold.
/--
info: refused inline-helper-use: u.h is claimed by a declaration in the module d, so inlining it would remove the store that the claim covers
inlined
refused inline-helper-use: u.h is claimed by a declaration in the module c, so inlining it would remove the store that the claim covers
inlined
-/
#guard_msgs in #eval do
  let clean := model "        %d.0 : base.Unit = py.declareGlobal(\"c\", \"h\", \"int\")\n"
  IO.println (← withOthers [clean, model (attrClaim "        ") (name := "d")])
  IO.println (← withOthers [model (attrClaim "        ")] (helpers := some #[uN "g"]))
  IO.println (← withOthers [model (attrClaim "        ")] (helpers := some #[uN "h", uN "g"]))
  IO.println (← withOthers [importU] (helpers := some #[]))

-- The un-inlining check tests the conditions again with the other modules that it gets: the
-- stage's result without other modules is no inlining of `base` with a claim on `u.h` in `c`.
/-- info: rejected: the input breaks inline-helper-use: u.h may be claimed or read by the module c, which names the script's module -/
#guard_msgs in #eval do
  match ← staged with
  | .error e => IO.println e
  | .ok (m, m', r) =>
    let c ← readText (model "        %d.0 : base.Unit = py.declareGlobal(\"u\", \"h\", \"int\")\n") "c.dyn"
    match Inline.check m m'.raw r #[c] with
    | .ok () => IO.println "accepted"
    | .error e => IO.println s!"rejected: {e}"

/-- The names that `Py.env` declares, each once. -/
private def envNames : List Name := (Base.names ++ Py.names).eraseDups

/-- The verification instructions of `Py.env`. -/
private def claimInsns : List Name :=
  envNames.filter fun n => match Py.env.get? n with
    | some (.insn (isig := σ) _) => σ.verification
    | _ => false

-- `knownClaims` is every verification instruction of `Py.env`, so that a new kind of claim fails
-- here before the stage skips it: until then, a claim of a kind that the stage doesn't know refuses
-- every helper.
/--
info: base.declareCell, base.declareValue, py.declareCell, py.declareAttr, py.declareSubscript, py.declareGlobal
-/
#guard_msgs in #eval IO.println (", ".intercalate (claimInsns.map Build.nameText))
#guard claimInsns.length == Inline.knownClaims.length && claimInsns.all Inline.knownClaims.contains

/-- Each instruction of `Py.env` with an operand named `module` or `moduleName`, and that
operand's position. -/
private def moduleInsns : List (Name × Nat) :=
  envNames.filterMap fun n => match Py.env.get? n with
    | some (.insn (isig := σ) _) =>
      (σ.argTypes.findIdx? fun p => p.name == "module" || p.name == "moduleName").map (n, ·)
    | _ => none

-- `moduleOperand?` gives the position of the module's name for every such instruction, so that a
-- new instruction that names a module fails here before the stage misses it.
/--
info: py.declareGlobal 0, py.stdClass 0, py.qualifiedRef 0, py.mkClosure 2, py.mkClosureWithDefaults 2, py.moduleDict 0, py.loadGlobal 0, py.importModule 0, py.importFrom 0
-/
#guard_msgs in #eval
  IO.println (", ".intercalate (moduleInsns.map fun (n, k) => s!"{Build.nameText n} {k}"))
#guard moduleInsns.all fun (n, k) => Inline.moduleOperand? n == some k

/-- `base` with `h`'s binding failing to a block of its own, which holds, inside a loop
invariant's region, a claim on the global `x`.  The stage folds the binding, so the splice prunes
that block of the copy. -/
private def claimInBindingFailure : String :=
  (base.replace "\"h\", 0, 1, false, false, \"a\") ^propagate.0()"
    "\"h\", 0, 1, false, false, \"a\") ^bad.0()").replace "      ret(%exc.1)
  }
  func @u.g(" "      ret(%exc.1)
    bad.0(%exc.9 : py.Value):
      %inv.9 : base.Unit = base.loopInvariant {
        inv.9():
          %d.9 : base.Unit = py.declareGlobal(\"u\", \"x\", \"int\")
          ret(true)
      }
      jump ^propagate.0(%exc.9)
  }
  func @u.g("

-- The stage refuses to prune a whole-run claim, even inside a region of the pruned block.
/-- info: refused inline-helper-use: a claim of h can't be reached once it is inlined -/
#guard_msgs in #eval do
  match ← stagedOf claimInBindingFailure with
  | .ok _ => IO.println "inlined"
  | .error e => IO.println e

/-- `claimInBindingFailure` with a when-run claim, of the same length, in place of its whole-run
claim: the stage inlines it, and prunes the copy's block `bad.0` with that claim. -/
private def bindingFailure : String :=
  claimInBindingFailure.replace "py.declareGlobal(\"u\", \"x\", \"int\")"
    "py.declareAttr(%exc.9, \"\", \"int\")"

-- `check` refuses a record whose pruned blocks hold a whole-run claim, before it compares the
-- copies with the input: the input is `claimInBindingFailure`, and the result and the record are
-- the stage's for `bindingFailure`, with the input's blocks of `h` put in the record's pruned
-- blocks.  The stage's own record for `bindingFailure` passes: a when-run claim may go with a
-- pruned block.
/--
info: accepted
rejected: the splice of h pruned a block that holds a whole-run claim
-/
#guard_msgs in #eval do
  let .ok m ← Module.read Py.env claimInBindingFailure "u.dyn" | IO.println "does not read"
  match ← stagedOf bindingFailure with
  | .error e => IO.println e
  | .ok (m₀, m', r) =>
    verdict m₀ m'.raw r
    let some h := m.raw.funcs.find? (fun (f : Func Py.env Info) => f.name == uN "h")
      | IO.println "no h"
    let r' := { r with copies := r.copies.map fun (c : Splice.CopyRecord Py.env Info) =>
      { c with pruned := c.pruned.map fun (k, b) => (k, h.blocks.getD k b) } }
    verdict m m'.raw r'

end StrataPython.Dyn.InlineTest
