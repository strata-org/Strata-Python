/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Exceptions
import StrataPython.Dyn.Sem.Concrete
import StrataPython.Dyn.Sem.Proto.Exceptions
meta import StrataPython.Dyn.Sem.Exceptions
meta import StrataPython.Dyn.Sem.Concrete
meta import StrataPython.Dyn.Sem.Proto.Exceptions

set_option autoImplicit false

/-!
# Exception text and context chaining

`str(e)` of built-in exceptions, against CPython 3.12.15: `str(ValueError())` is `''`,
`str(ValueError('x'))` is `'x'`, `str(ValueError(1, 'a'))` is `"(1, 'a')"`, `str(KeyError('a'))`
is `"'a'"`, `str(KeyError('a', 'b'))` is `"('a', 'b')"`, `str(ValueError((1,)))` is `'(1,)'`,
`str(ValueError(None))` is `'None'` and `str(ValueError(1.5))` is `'1.5'`.
-/

namespace StrataPython.Dyn.Sem.ExceptionsTest

open StrataPython.Dyn.Sem

/-- An exception of the class `cls` with the arguments `args`. -/
def strOf (cls : Builtin) (args : Array Value) : Option String :=
  excStr (.builtin cls) (.tuple args)

#guard strOf .ValueError #[] == some ""
#guard strOf .ValueError #[.ofString "x"] == some "x"
#guard strOf .ValueError #[.int 1, .ofString "a"] == some "(1, 'a')"
#guard strOf .KeyError #[.ofString "a"] == some "'a'"
#guard strOf .KeyError #[.ofString "a", .ofString "b"] == some "('a', 'b')"
#guard strOf .ValueError #[.tuple #[.int 1]] == some "(1,)"
#guard strOf .ValueError #[.none] == some "None"
#guard strOf .ValueError #[.ofFloat 1.5] == some "1.5"
-- A class with a text of its own has none here: `str(OSError(2, "No such file"))` is
-- `[Errno 2] No such file`.
#guard strOf .OSError #[.int 2, .ofString "No such file"] == none
#guard strOf .FileNotFoundError #[.int 2, .ofString "No such file"] == none
#guard strOf .SyntaxError #[.ofString "msg"] == none
-- An argument whose `str` needs its protocol has no text yet.
#guard strOf .ValueError #[.obj 3] == none
-- The caller's view of an argument, by the method that gives its text: here the object 3 is a
-- `str` subclass instance with the text `k` whose `__repr__`, but not its `__str__`, is `str`'s.
def viewK (slot : String) (v : Value) : Value :=
  if slot == "__repr__" && v == .obj 3 then .ofString "k" else v
#guard excStr (.builtin .KeyError) (.tuple #[.obj 3]) viewK == some "'k'"
#guard excStr (.builtin .ValueError) (.tuple #[.obj 3, .int 1]) viewK == some "('k', 1)"
#guard excStr (.builtin .ValueError) (.tuple #[.obj 3]) viewK == none

/-! ## Chaining to the handled exception -/

open Strata.Dyn.Exec Strata.Dyn.Exec.Effects

-- These trees need tags but neither call a function nor access a heap cell.
local instance : Decode Run := ⟨Ty.decode Run fun
  | 2, _ => Value
  | 3, _ => Except Value Value
  | 4, _ => CellObj
  | _, _ => Unit⟩

private def walkTags : Tags Run :=
  let v : Ty := .app 2 []
  ⟨⟨v, rfl⟩, ⟨Ty.ref v, rfl⟩, ⟨.app 3 [], rfl⟩, ⟨.app 4 [], rfl⟩, [v]⟩

private def exceptionWorld (contexts : Array Value) (handled : Value := .none) : World Run :=
  { store := { objs := contexts.map fun context =>
      { cls := .builtin .ValueError, payload := .exc { context := context } } },
    handled := ⟨handled⟩ }

private def walkEnv : Reading.Env (Dec Run) (World Run) [] where
  answer _ _ _ := .error (.failure "unexpected request")
  bind _ _ _ _ _ := some (.failure "unexpected bind")

local instance : PyWrites (PyM Run .writes true) Value :=
  writesRecord (fun _ _ _ => PyM.failure "unexpected built-in call")

private def contextAfter (m : PyM Run .writes true Unit) (w : World Run) (id : ObjId) :
    Except String Value := do
  let t := treeOf m.1 [] [] Unit walkTags #[] ⟨0⟩ .ret
    (fun _ => semanticGap "unexpected raise")
  let r := Reading.read walkEnv (fun _ => 0) t 0 ⟨#[], #[]⟩ w
  match r.out with
  | .done _ =>
    match r.world.store.get? id with
    | some { payload := .exc e, .. } => pure e.context
    | _ => .error "not an exception"
  | .stop (.fault (.gap msg)) => .error msg
  | .stop (.fault f) => .error (reprStr f)
  | .stop (.jump _) => .error "unexpected jump"

-- Object 2 is about to link to object 0; cut the link back to 2.
#guard contextAfter (Proto.cutCycle (.obj 2) 2 (.obj 0) (.obj 0) false)
  (exceptionWorld #[.obj 1, .obj 2, .none]) 1 matches .ok .none

-- The slow pointer has to advance before it meets the fast pointer in 0 → 1 → 2 → 1.
#guard contextAfter (Proto.cutCycle (.obj 3) 3 (.obj 0) (.obj 0) false)
  (exceptionWorld #[.obj 1, .obj 2, .obj 1, .none]) 2 matches .ok (.obj 1)

/-- Expose a chain longer than the actual store so the production bound can be observed on a
small fixture. The real store still supplies the size, the handled exception and the write. -/
private def syntheticChain (length : Nat) : PyM Run .writes true Unit :=
  let writes : PyWrites (PyM Run .writes true) Value := inferInstance
  letI : PyWrites (PyM Run .writes true) Value := { writes with
    objView := fun
      | .obj id => pure (some (Prim.viewOf (.exc
          { context := if id < length then .obj (id + 1) else .none })))
      | _ => pure none }
  Proto.chainContext (.obj 0)

private def fuelCase (size length : Nat) : Except String Bool :=
  (contextAfter (syntheticChain length)
    (exceptionWorld (Array.replicate size .none) (.obj 1)) 0).map (· == .obj 1)

-- Pin the chosen budget, including its slack, not a tight bound for a real chain.
-- Size 2 gives 6 steps and size 4 gives 10; one more step must fail in each fixture.
#guard fuelCase 2 6 matches .ok true
#guard fuelCase 4 10 matches .ok true
/-- info: Except.error "a __context__ chain longer than the model follows" -/
#guard_msgs in #eval fuelCase 2 7
/-- info: Except.error "a __context__ chain longer than the model follows" -/
#guard_msgs in #eval fuelCase 4 11

end StrataPython.Dyn.Sem.ExceptionsTest
