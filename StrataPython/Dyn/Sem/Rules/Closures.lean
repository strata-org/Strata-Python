/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Assembly
public import StrataPython.Dyn.Sem.PyTypes

set_option autoImplicit false

/-!
# Closures

`mkClosure` binds a translated function's code to its cells and makes the function object that
holds the closure, its `__name__` and its `__module__`, which it reads from the module's
`__name__` global, as CPython's `MAKE_FUNCTION` does, and the objects of its captures, which its
`__closure__` shows (`closureValues`).  `mkClosureWithDefaults` does the same for a function with
defaults, and keeps its `__defaults__` and `__kwdefaults__` on the function object.  They are the
rules that bind cells into a closure, so they are written directly in `Sem`, with their own proofs.
-/

namespace StrataPython.Dyn.Sem.Rules

open Strata.Dyn.Exec

@[expose] public section

variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

/-- The function object of the code `c`, named `name`, whose `__module__` is `modName` and whose
captures are `freeCells` (`FuncObj.freeCells`); a class body if its name is `<body>`, which no `def`
can have. -/
def funcObj (c : FuncCode σ) (name : String) (modName : Value) (freeCells : Option (Array Value)) :
    Obj σ :=
  ⟨.builtin .function, none, #[],
    .func { code := c, name, «module» := modName, freeCells, classBody := name == "<body>" }⟩

/-- The object of the capture `x`, whose tag is `t`, if `t` is the tag `tc` of a cell object, and
`none` for a capture of any other type. -/
def cellValue? (tc : TagOf σ CellObj) {a : Type} (t : TagOf σ a) (x : a) : Option Value :=
  if h : t.tag = tc.tag then
    let c : CellObj := cast (t.ok.symm.trans ((congrArg (Decode.decode σ) h).trans tc.ok)) x
    some c.obj
  else none

/-- The objects of the captures `cells` of the types `cs` (with their tags `ts`), in their order,
when every capture is a cell object (of the tag `tc`); `none` when some capture is of another
type. -/
def closureList (tc : TagOf σ CellObj) : (cs : List Type) → TagsOf σ cs → Payload cs →
    Option (List Value)
  | [], _, _ => some []
  | [_], ts, x => (cellValue? tc ts.head x).map ([·])
  | _ :: _ :: cs, ts, (x, rest) => do
    let v ← cellValue? tc ts.head x
    let vs ← closureList tc (_ :: cs) ts.tail rest
    pure (v :: vs)

/-- `FuncObj.freeCells` of a function whose captures are `cells`: their objects, in capture order,
when all are cell objects; `none` when one is a machine cell. -/
def closureValues (tc : TagOf σ CellObj) (cs : List Type) [ts : TagsOf σ cs] (cells : Payload cs) :
    Option (Array Value) :=
  (closureList tc cs ts cells).map List.toArray

/-- The value of the global `__name__` of `module`: `None` if it has no cell, or its cell is
unassigned. -/
def moduleName (module : String) : Sem ε E Value := do
  match (← getThe (Modules σ)).cell? module "__name__" with
  | some r =>
    match ← readRef r with
    | .undef _ => pure .none
    | v => pure v
  | none => pure .none

/-- A new function object of the code `c`, named `name`, whose `__module__` is the `__name__`
global of `module` and whose captures are `freeCells`. -/
def allocFunc (c : FuncCode σ) (name module : String) (freeCells : Option (Array Value)) :
    Sem ε E Value := do
  let m ← moduleName module
  modifyGetThe (ObjStore σ) fun st => (Value.obj st.size, (st.alloc (funcObj c name m freeCells)).1)

/-- A function whose globals are those of the module `module`; its `__module__` is that module's
`__name__` global. -/
@[dyn_sem Py.mkClosure] def mkClosure {cs : List Type} [TagsOf σ cs]
    (code : FnRef σ (cs ++ [Value, Value]) (Except Value Value)) (name module : String)
    (cells : Payload cs) : Sem ε E Value := do
  let f ← bindAll cs code cells
  allocFunc (.plain f) name module (closureValues (PyLang.tagCellObj ε) cs cells)

/-- A function with defaults, whose globals are those of the module `module`: its `__defaults__`
is `defaults` and its `__kwdefaults__` is `kwdefaults`, which its calls pass to `code`. -/
@[dyn_sem Py.mkClosureWithDefaults] def mkClosureWithDefaults {cs : List Type} [TagsOf σ cs]
    (code : FnRef σ (cs ++ [Value, Value, Value, Value]) (Except Value Value))
    (name module : String) (defaults kwdefaults : Value) (cells : Payload cs) : Sem ε E Value := do
  let f ← bindAll cs code cells
  allocFunc (.withDefaults f defaults kwdefaults) name module
    (closureValues (PyLang.tagCellObj ε) cs cells)

end

end StrataPython.Dyn.Sem.Rules
