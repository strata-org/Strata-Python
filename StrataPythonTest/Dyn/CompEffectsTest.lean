/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.CompEffects
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.CompEffects
meta import StrataDyn.DDMRead
import StrataDyn.Env.WF
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The comprehension-effects check on Dyn modules

Small modules, read with `Module.read`, for the rules that are easiest to show on Dyn: the pushes
and pops of handlers inside a comprehension (an exception edge between a push and its pop
included), `is` between values that aren't `None`, a write of a local, a write, a delete or a read
of a global through the module's dict, a read of `main`, the class of an `except`, a `get` used
twice, a call of a value that no instruction made, a call of a model function imported from another
module than the one it is allowed from or deleted later, a function left besides the module body and
`main`, and the uses of the module's dict that the check of `GlobalUses.lean` refuses. `base` is a module whose
comprehension pushes and pops one handler; each case changes one line of it. The rules for calls,
imports and sources are tested on translated programs too, in
`StrataPythonTestExtra/DynInlineTest.lean`.
-/

namespace StrataPython.Dyn.CompEffectsTest

open Strata.Dyn StrataPython.Dyn

/-- A module of `<module>` and `main`, whose comprehension pushes the item as the exception being
handled, pops it, and adds the item. -/
private def base : String := r#"module m {
  func @|m.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %d.0 : py.Value = py.moduleDict("m")
      %clo.0 : py.Value = py.mkClosure[[]](@m.main, "main", "m")
      %key.0 : py.Value = py.strLit("main")
      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %clo.0) ^propagate.0()
      %main.0 : py.Value = py.loadGlobal("m", "main") ^propagate.0()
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
  func @m.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %xs.0 : py.Value = py.mkList
      %list.0 : py.Value = py.listComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
          %prev.0 : py.Value = py.pushExcInfo(%item.0)
          %pop.0 : base.Unit = py.popExcept(%prev.0)
          %append.0 : base.Unit = py.compAppend(%out.0) ^propagate.1() {
            elt.0():
              %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
              ret(%ok.0)
          }
          %unit.0 : base.Unit = base.unit
          %ok.1 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
          ret(%ok.1)
        propagate.1(%exc.4 : py.Value):
          %exc.5 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.4)
          ret(%exc.5)
      }
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"#

/-- Read `text`, run the check, and print its outcome. -/
private def effects (text : String) : IO Unit := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match CompEffects.check m ["_pyhard_aws", "demo_task"]
        [("_pyhard_aws", "_pyhard_call_dynamodb_ListTables")] with
    | .ok c => IO.println s!"accepted: {c.comprehensions} comprehension(s)"
    | .error (_, msg) => IO.println s!"refused: {msg}"

/-- `base` with `old` replaced by `new`. -/
private def edit (old new : String) : String := base.replace old new

private def push : String := "          %prev.0 : py.Value = py.pushExcInfo(%item.0)\n"
private def pop : String := "          %pop.0 : base.Unit = py.popExcept(%prev.0)\n"

/-- info: accepted: 1 comprehension(s) -/
#guard_msgs in #eval effects base

-- A push that no pop matches.
/-- info: refused: a region inside a comprehension leaves with a handler's push not popped -/
#guard_msgs in #eval effects (edit pop "")

-- Two pushes, popped outer first.
/-- info: refused: a pop inside a comprehension that is not of the innermost open push -/
#guard_msgs in #eval effects (edit push (push ++
  "          %prev.1 : py.Value = py.pushExcInfo(%item.0)\n" ++ pop ++
  "          %pop.1 : base.Unit = py.popExcept(%prev.1)\n") |>.replace (pop ++ "          %append") "          %append")

-- A pop of a value that no push of the comprehension made.
/-- info: refused: a pop inside a comprehension with no push of its own open -/
#guard_msgs in #eval effects (edit (push ++ pop) "          %pop.0 : base.Unit = py.popExcept(%item.0)\n")

-- A push in the element's region, nested in the comprehension, with no pop.
/-- info: refused: a region inside a comprehension leaves with a handler's push not popped -/
#guard_msgs in #eval effects (base.replace "            elt.0():\n"
  "            elt.0():\n              %p.9 : py.Value = py.pushExcInfo(%item.0)\n")

-- A pop of the push's operand while the push is open.
/-- info: refused: a pop inside a comprehension that is not of the innermost open push -/
#guard_msgs in #eval effects (edit pop "          %pop.0 : base.Unit = py.popExcept(%item.0)\n")

-- A push in main before the comprehension, popped inside it.
/-- info: refused: a pop inside a comprehension with no push of its own open -/
#guard_msgs in #eval effects ((edit (push ++ pop) "          %pop.0 : base.Unit = py.popExcept(%prev.0)\n").replace
  "      %xs.0 : py.Value = py.mkList\n"
  "      %xs.0 : py.Value = py.mkList\n      %prev.0 : py.Value = py.pushExcInfo(%xs.0)\n")

-- `is` between two tuples.
/-- info: refused: is or is not inside a comprehension, with no operand None -/
#guard_msgs in #eval effects (edit pop (pop ++ "          %t.0 : py.Value = py.mkTuple\n" ++
  "          %is.0 : py.Value = py.is(%t.0, %t.0)\n"))

-- `is None` is allowed.
/-- info: accepted: 1 comprehension(s) -/
#guard_msgs in #eval effects (edit pop (pop ++ "          %n.0 : py.Value = py.noneLit\n" ++
  "          %is.0 : py.Value = py.is(%item.0, %n.0)\n"))

-- A write of a cell.
/-- info: refused: base.refSet inside a comprehension -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %c.0 : base.Ref(py.Value) = base.refNew[py.Value](%item.0)\n" ++
  "          %s.0 : base.Unit = base.refSet[py.Value](%c.0, %item.0)\n"))

/-- `base` with the module's dict and the key `"count"` made in main before the comprehension, and
`instr` after the comprehension's pop. -/
private def withDict (instr : String) : String :=
  edit "      %list.0 :"
    ("      %g.d.0 : py.Value = py.moduleDict(\"m\")\n" ++
     "      %g.k.0 : py.Value = py.strLit(\"count\")\n      %list.0 :")
  |>.replace pop (pop ++ instr)

-- A write of a global, through the module's dict that main got before the comprehension.
/-- info: refused: a write of the global count inside a comprehension -/
#guard_msgs in #eval effects (withDict
  "          %s.0 : base.Unit = py.setItem(%g.d.0, %g.k.0, %item.0) ^propagate.1()\n")

-- A deletion of a global.
/-- info: refused: a delete of the global count inside a comprehension -/
#guard_msgs in #eval effects (withDict
  "          %s.0 : base.Unit = py.delItem(%g.d.0, %g.k.0) ^propagate.1()\n")

-- A read of a global through the module's dict.
/-- info: refused: a read of the global count through the module's dict inside a comprehension -/
#guard_msgs in #eval effects (withDict
  "          %s.0 : py.Value = py.getItem(%g.d.0, %g.k.0) ^propagate.1()\n")

-- The module's dict, got inside the comprehension.
/-- info: refused: py.moduleDict inside a comprehension -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %d.9 : py.Value = py.moduleDict(\"m\")\n"))

-- An instruction between the push and its pop that raises: its error edge goes to a block of its
-- own, which leaves the region with the push open.
/-- info: refused: a region inside a comprehension leaves with a handler's push not popped -/
#guard_msgs in #eval effects (edit pop
  ("          %k.0 : py.Value = py.getItem(%item.0, %item.0) ^propagate.2()\n" ++ pop)
  |>.replace "          ret(%exc.5)\n"
    ("          ret(%exc.5)\n        propagate.2(%exc.6 : py.Value):\n" ++
     "          %exc.7 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.6)\n" ++
     "          ret(%exc.7)\n"))

-- A read of `main`.
/-- info: refused: a read of the function main inside a comprehension -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %m.0 : py.Value = py.loadGlobal(\"m\", \"main\") ^propagate.1()\n"))

-- An `except` whose class is a value of the program, not a built-in.
/-- info: refused: an except clause inside a comprehension whose class is not a built-in -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %match.0 : base.Bool = py.excMatch(%item.0, %item.0) ^propagate.1()\n"))

-- An `except` of the built-in `Exception`.
/-- info: accepted: 1 comprehension(s) -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %E.0 : py.Value = py.loadGlobal(\"m\", \"Exception\") ^propagate.1()\n" ++
  "          %match.0 : base.Bool = py.excMatch(%item.0, %E.0) ^propagate.1()\n"))

-- A function left besides the module body and `main`.
/-- info: refused: a function other than the module body and main is left: m.g -/
#guard_msgs in #eval effects (edit "  func @m.main" ("  extern func @m.g(%x.0 : py.Value) -> base.Except(py.Value, py.Value)\n" ++
  "  func @m.main"))

-- Two paths that reach one block, one with a handler's push open and one without.
/-- info: refused: a block inside a comprehension reached with different handlers open -/
#guard_msgs in #eval effects (edit (push ++ pop) (
  "          %c.0 : base.Bool = py.truthy(%item.0) ^propagate.1()\n" ++
  "          branch(%c.0) ^a.0() ^b.0()\n" ++
  "        a.0():\n" ++
  "          %prev.0 : py.Value = py.pushExcInfo(%item.0)\n" ++
  "          jump ^j.0()\n" ++
  "        b.0():\n" ++
  "          jump ^j.0()\n" ++
  "        j.0():\n"))

-- An `except` of a tuple of built-ins.
/-- info: accepted: 1 comprehension(s) -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %E.0 : py.Value = py.loadGlobal(\"m\", \"Exception\") ^propagate.1()\n" ++
  "          %T.0 : py.Value = py.loadGlobal(\"m\", \"TypeError\") ^propagate.1()\n" ++
  "          %tup.0 : py.Value = py.mkTuple(%E.0, %T.0)\n" ++
  "          %match.0 : base.Bool = py.excMatch(%item.0, %tup.0) ^propagate.1()\n"))

-- An `except` of `Exception` when the module binds a global of that name.
/-- info: refused: an except clause inside a comprehension whose class is not a built-in -/
#guard_msgs in #eval effects ((edit pop (pop ++
  "          %E.0 : py.Value = py.loadGlobal(\"m\", \"Exception\") ^propagate.1()\n" ++
  "          %match.0 : base.Bool = py.excMatch(%item.0, %E.0) ^propagate.1()\n")).replace
  "      %main.0 : py.Value = py.loadGlobal" ("      %n.9 : py.Value = py.noneLit\n" ++
  "      %E.k.0 : py.Value = py.strLit(\"Exception\")\n" ++
  "      %set.9 : base.Unit = py.setItem(%d.0, %E.k.0, %n.9) ^propagate.0()\n" ++
  "      %main.0 : py.Value = py.loadGlobal"))

-- A `get` attribute called twice.
/-- info: refused: a call in a comprehension or as its source of something other than a model function of the AWS calls, len or a get method -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %g.0 : py.Value = py.attr(%item.0, \"get\") ^propagate.1()\n" ++
  "          %t.0 : py.Value = py.mkTuple(%item.0)\n" ++
  "          %k.0 : py.Value = py.mkKwargs\n" ++
  "          %c.0 : py.Value = py.call(%g.0, %t.0, %k.0) ^propagate.1()\n" ++
  "          %k.1 : py.Value = py.mkKwargs\n" ++
  "          %c.1 : py.Value = py.call(%g.0, %t.0, %k.1) ^propagate.1()\n"))

-- A call of the comprehension's item, which no instruction made.
/-- info: refused: a call in a comprehension or as its source of a value that no instruction made -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %t.0 : py.Value = py.mkTuple\n" ++
  "          %k.0 : py.Value = py.mkKwargs\n" ++
  "          %c.0 : py.Value = py.call(%item.0, %t.0, %k.0) ^propagate.1()\n"))

/-- `base` whose comprehension calls the global `_pyhard_call_dynamodb_ListTables`, which the module
body imports from the module `md` before `main`'s definition. -/
private def modelCall (md : String) : String :=
  (edit pop (pop ++
    "          %f.0 : py.Value = py.loadGlobal(\"m\", \"_pyhard_call_dynamodb_ListTables\") ^propagate.1()\n" ++
    "          %t.0 : py.Value = py.mkTuple\n" ++
    "          %k.0 : py.Value = py.mkKwargs\n" ++
    "          %c.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^propagate.1()\n")).replace
    "      %clo.0" (
    s!"      %f.0 : py.Value = py.importFrom(\"{md}\", \"_pyhard_call_dynamodb_ListTables\") ^propagate.0()\n" ++
    "      %f.k.0 : py.Value = py.strLit(\"_pyhard_call_dynamodb_ListTables\")\n" ++
    "      %fset.0 : base.Unit = py.setItem(%d.0, %f.k.0, %f.0) ^propagate.0()\n" ++
    "      %clo.0")

-- A call of the AWS model function that `effects` allows, imported from its own module.
/-- info: accepted: 1 comprehension(s) -/
#guard_msgs in #eval effects (modelCall "_pyhard_aws")

-- A call of a function with the same name, imported from another model module.
/-- info: refused: a call of _pyhard_call_dynamodb_ListTables in a comprehension or as its source: only the model functions of the AWS calls, len and a get method may be called there -/
#guard_msgs in #eval effects (modelCall "demo_task")

-- The same call, when the module body deletes the global after main's definition.
/-- info: refused: a call of _pyhard_call_dynamodb_ListTables in a comprehension or as its source: only the model functions of the AWS calls, len and a get method may be called there -/
#guard_msgs in #eval effects ((modelCall "_pyhard_aws").replace
  "      %main.0 : py.Value = py.loadGlobal" (
  "      %f.k.1 : py.Value = py.strLit(\"_pyhard_call_dynamodb_ListTables\")\n" ++
  "      %del.9 : base.Unit = py.delItem(%d.0, %f.k.1) ^propagate.0()\n" ++
  "      %main.0 : py.Value = py.loadGlobal"))

-- The dict of a module that no constant names.
/-- info: refused: a py.moduleDict of another module than m, or of a module that no constant names -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %m.9 : base.String = const \"m\"\n" ++
  "          jump ^s.0(%m.9)\n" ++
  "        s.0(%md.0 : base.String):\n" ++
  "          %c.0 : py.Value = py.moduleDict(%md.0)\n"))

-- The dict of another module.
/-- info: refused: a py.moduleDict of another module than m, or of a module that no constant names -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %c.0 : py.Value = py.moduleDict(\"_pyhard_aws\")\n"))

-- The module's dict, got in a ghost's initializer.
/-- info: refused: a py.moduleDict in a ghost -/
#guard_msgs in #eval effects (edit "module m {\n" ("module m {\n" ++
  "  ghost @m.saved : py.Value = {\n" ++
  "    init.0():\n" ++
  "      %d.9 : py.Value = py.moduleDict(\"m\")\n" ++
  "      ret(%d.9)\n" ++
  "  }\n"))

-- The module's dict as an element of a tuple, in the module body.
/-- info: refused: a use of the module's dict that is not the dict of a py.setItem, py.delItem, py.getItem or py.getOptionalItem -/
#guard_msgs in #eval effects (edit "      %tuple.0 : py.Value = py.mkTuple\n"
  "      %tuple.0 : py.Value = py.mkTuple\n      %t.9 : py.Value = py.mkTuple(%d.0)\n")

-- The module's dict stored into itself.
/-- info: refused: a module's dict used as another operand than the dict of a dict operation -/
#guard_msgs in #eval effects (edit "      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %clo.0)"
  "      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %d.0)")

-- A key that is not a str literal.
/-- info: refused: a key of a module's dict that is not a py.strLit of a constant -/
#guard_msgs in #eval effects (edit "      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %clo.0)"
  "      %set.0 : base.Unit = py.setItem(%d.0, %clo.0, %clo.0)")

-- A read of a global whose name is not a constant, which could be setattr.
/-- info: refused: a read of a global or a module member that constants don't name -/
#guard_msgs in #eval effects (edit pop (pop ++
  "          %n.9 : base.String = const \"setattr\"\n" ++
  "          jump ^s.0(%n.9)\n" ++
  "        s.0(%nm.0 : base.String):\n" ++
  "          %f.0 : py.Value = py.loadGlobal(\"m\", %nm.0) ^propagate.1()\n"))

/-- The module of `edit pop pop` with `instrs` in the module body, before `main`'s load. -/
private def inBody (instrs : String) : String :=
  (edit pop pop).replace "      %main.0 : py.Value = py.loadGlobal" (instrs ++
    "      %main.0 : py.Value = py.loadGlobal")

-- A read of the built-in setattr through its module, in the module body.
/-- info: refused: a read of the built-in setattr, which writes attributes -/
#guard_msgs in #eval effects (inBody
  "      %f.9 : py.Value = py.qualifiedRef(\"builtins\", \"setattr\") ^propagate.0()\n")

-- A reference into another module than builtins, in the module body: it reaches the module's
-- members, such as functools.update_wrapper, which writes attributes, without an import.
/-- info: refused: a reference into the module functools, which is not builtins -/
#guard_msgs in #eval effects (inBody
  "      %f.9 : py.Value = py.qualifiedRef(\"functools\", \"update_wrapper\") ^propagate.0()\n")

-- A read of a global of another module, in the module body.
/-- info: refused: a read of a global of the module _pyhard_aws, which is not this module -/
#guard_msgs in #eval effects (inBody
  "      %f.9 : py.Value = py.loadGlobal(\"_pyhard_aws\", \"x\") ^propagate.0()\n")

end StrataPython.Dyn.CompEffectsTest
