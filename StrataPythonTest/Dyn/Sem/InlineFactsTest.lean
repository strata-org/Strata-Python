/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Table
meta import StrataPython.Dyn.Sem.Table

set_option autoImplicit false

/-!
# What changes the handled exception, and what changes and reads the module globals

Inlining a helper function into its caller removes a call and a frame, and keeps every other
instruction. Three facts about the Python rules make that keep every run, and these checks pin them:

* **F1.** Only `py.pushExcInfo`, `py.pushPending` and `py.popExcept` change the exception being
  handled. Every definition that the rules reach reads and writes the `Handled` part only through
  `Prim.handledGet` and `Prim.setHandled`, never through the world's constructor. `writesRecord`
  builds the record of the primitives that a rule may write with, and its field `setHandled` is
  `Prim.setHandled`; no other definition names `Prim.setHandled`, and only the rules of the three
  operations take that field. So a call changes the exception being handled only through the push
  and pop instructions of the body it runs.
* **F2.** A module global changes only through its global cell. Only `Prim.moduleAdd` and
  `Rules.globalCell` change the module table, and neither removes or replaces an entry or a cell:
  `Prim.moduleAdd` adds a module that the table lacks, with no cells, and `Rules.globalCell` adds a
  cell that the module lacks. Only `Rules.globalCell`, `Prim.globalGetT` and `Rules.moduleName` take
  a cell out of a module's entry, and of those only `Rules.globalCell` gives the cell to the program;
  the other two read its value. `Rules.globalCell` itself is reached only as the rule of
  `py.globalCell`. So a program writes a global only by `base.refSet` on a cell that `py.globalCell`
  gave it.
* **F3.** Apart from the rule of `py.loadGlobal`, a rule reads a global of the script's own module
  in two cases only: when its name is a name of the `builtins` module, and to test whether its value
  is a given module. By F2's checks, a global's value is read out of its cell only by
  `Prim.globalGetT`, by `Rules.moduleName` (which reads `__name__`), and by the program through the
  cell that `py.globalCell` gave it. Apart from the field `globalGet` of the `PyReads` instance at
  `PyM`, only these definitions name `Prim.globalGetT`, `Prim.globalGet` or the field
  `PyReads.globalGet`:
  * `Proto.loadGlobal`, which only the rule of `py.loadGlobal` reaches;
  * `Modules.sourceGlobal`, whose names are a `Modules.SourceName`, each a name of the `builtins`
    module (the `#guard` on `sourceNames`);
  * `Modules.globalsName` and `Prim.notImplementedGlobal`, which read `__name__` and `NotImplemented`;
  * `Modules.globalIsModule`, which gives only whether the global is the module of a given name.
* All three rest on no rule saving the whole world and putting it back: only the core's own tree
  functions write the whole world, and only the world's own instances give a part of it.

Each check walks every definition that an operation of the table reaches, outside the trusted
names (`#py_part_writers`), so that one of them that reaches the part, the setter, the field or the
cell outside the trusted names fails it. Each check also rejects a list of operations that gets
around it.
-/

namespace StrataPython.Dyn.Sem.InlineFactsTest

open StrataPython.Dyn.Sem Strata.Dyn.Exec

/-! ## Operations that the checks must reject

Each is a way around one check, in its own list of operations. -/

section
variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

/-- A write of the handled exception outside the two primitives. -/
def handledWrite : Sem ε E Unit := modifyThe Handled fun _ => ⟨.none⟩
def HandledWrite.ops : List (Sem ε E Unit) := [handledWrite (σ := σ)]

/-- A direct call of the setter, not through `writesRecord`. -/
def setterCall : Sem ε E Unit := runTotalFree "x" #[] (Prim.setHandled (σ := σ) .none)
def SetterCall.ops : List (Sem ε E Unit) := [setterCall (σ := σ)]

/-- The setter's field taken by another rule. -/
def fieldCall : Sem ε E Unit :=
  runTotalFree "x" #[] (PyWrites.setHandled Value.none : PyM σ .writes true Unit)
def FieldCall.ops : List (Sem ε E Unit) := [fieldCall (σ := σ)]

/-- A global's cell taken by another rule. -/
def cellTake : Sem ε E Unit := Rules.globalCell (σ := σ) "m" "g" *> pure ()
def CellTake.ops : List (Sem ε E Unit) := [cellTake (σ := σ)]

/-- A global read through the primitive, outside the trusted readers. -/
def primRead : Sem ε E Unit := runTotalFree "x" #[] (Prim.globalGet (σ := σ) "m" "g") *> pure ()
def PrimRead.ops : List (Sem ε E Unit) := [primRead (σ := σ)]

/-- A global read through the class field, outside the trusted readers. -/
def fieldRead : Sem ε E Unit :=
  runTotalFree "x" #[] (PyReads.globalGet "m" "g" : PyM σ .reads true (Option Value)) *> pure ()
def FieldRead.ops : List (Sem ε E Unit) := [fieldRead (σ := σ)]

/-- The load of a global, by a name that another rule chooses. -/
def loadCall : Sem ε E Unit :=
  runTotalFree "x" #[] (Proto.loadGlobal (m := PyM σ .calls true) "m" "g") *> pure ()
def LoadCall.ops : List (Sem ε E Unit) := [loadCall (σ := σ)]

/-- A global read below the rule monad, as a rule written at `Sem` would read it. -/
def cellRead : Sem ε E Unit := Prim.globalGetT (σ := σ) "m" "g" fun _ => pure ()
def CellRead.ops : List (Sem ε E Unit) := [cellRead (σ := σ)]

/-- The rule of `py.loadGlobal` run by another rule, with a name that it chooses. -/
def ruleCall (err : Target E [Value]) : Sem ε E Unit := Rules.loadGlobal (σ := σ) "m" "g" err *> pure ()
def RuleCall.ops (err : Target E [Value]) : List (Sem ε E Unit) := [ruleCall (σ := σ) err]

/-- A module's entry removed from the table, so that the next `py.globalCell` makes a new cell. -/
def tableErase : Sem ε E Unit := modifyThe (Modules σ) fun m => { m with map := m.map.erase "m" }
def TableErase.ops : List (Sem ε E Unit) := [tableErase (σ := σ)]

/-- The whole world as a part of itself, through an instance written by hand, saved and put back. -/
def wholeWorld : Sem ε E Unit := do
  let i : Strata.Dyn.Exec.HasPart ε.W ε.W := { get := fun w => w, set := fun _ p => p }
  let w ← (@MonadStateOf.get ε.W _ (@Sem.instMonadStateOf _ _ _ i))
  @MonadStateOf.set ε.W _ (@Sem.instMonadStateOf _ _ _ i) w
def WholeWorld.ops : List (Sem ε E Unit) := [wholeWorld]

/-- The whole world saved and put back, which would restore the handled exception and the module
table. -/
def restore (body : Sem ε E Unit) : Sem ε E Unit := do
  let w ← (Sem.update fun w => (w, .ret w) : Sem ε E ε.W)
  body
  Sem.update fun _ => (w, .ret ())
def Restore.ops : List (Sem ε E Unit) := [restore (pure ())]

end

section
variable {σ : Type} [Store σ] [Decode σ] {E : Type}

/-- The handled exception written through the part's instance, at the concrete world. -/
def instanceWrite : Sem (BEff σ []) E Unit :=
  @modifyThe Handled _ (@Sem.instMonadStateOf _ _ _ World.instHasPart_handled) fun _ => ⟨.none⟩
def InstanceWrite.ops : List (Sem (BEff σ []) E Unit) := [instanceWrite (σ := σ)]

/-- The handled exception written through the world's constructor, at the concrete world. -/
def worldWrite : Sem (BEff σ []) E Unit :=
  .update fun (w : World σ) => ({ w with handled := ⟨.none⟩ }, .ret ())
def WorldWrite.ops : List (Sem (BEff σ []) E Unit) := [worldWrite (σ := σ)]

/-- A global's cell read through the world's field, at the concrete world. -/
def worldCell : Sem (BEff σ []) E (Option (Ref σ Value)) :=
  .update fun (w : World σ) => (w, .ret ((w.modules.map["m"]?).bind fun e => e.cells["g"]?))
def WorldCell.ops : List (Sem (BEff σ []) E Unit) := [worldCell (σ := σ) *> pure ()]

end

end StrataPython.Dyn.Sem.InlineFactsTest

open StrataPython.Dyn.Sem StrataPython.Dyn.Sem.InlineFactsTest

/-! ## The checks

Each check is a macro, so that the table's operations and each list of operations above get exactly
the same check. -/

/-- F1: the `Handled` part is read and written only by the two primitives, and the world's
constructor is named only by the parts' instances. -/
macro "#check_handled_part " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [World.instHasPart_handled, PyLang.handled, World.mk])
    (trusted := [Prim.setHandled, Prim.handledGet,
      World.instHasPart_depth, World.instHasPart_store, World.instHasPart_modules,
      World.instHasPart_handled, World.instHasPart_guard, World.instHasPart_out]))

/-- F1: only `writesRecord` names the setter, and the walk still checks every other primitive that
it names; only the rules of the three operations take the setter's field. -/
macro "#check_handled_setter " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Prim.setHandled, PyWrites.setHandled])
    (trusted := [PySem.impl.py.pushExcInfo, PySem.impl.py.pushPending, PySem.impl.py.popExcept])
    (allowed := [writesRecord]))

/-- F2: the module table is changed only by `Prim.moduleAdd` and `Rules.globalCell`, and read only
by these primitives and rules: `Prim.globalGetT` and `Rules.moduleName` read a global's value,
`Prim.modulesGet` reads the table, and `Prim.storeAndTable` reads the run's model table with the
store, in one read of the world (the example below). -/
macro "#check_module_table " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [World.instHasPart_modules, PyLang.modules])
    (trusted := [Prim.moduleAdd, Prim.globalGetT, Prim.modulesGet, Prim.storeAndTable,
      Rules.moduleName, Rules.globalCell]))

/-- F2: only these three take a cell out of a module's entry, whatever route gave them the table:
`Rules.globalCell` gives the cell, and `Prim.globalGetT` and `Rules.moduleName` read its value. -/
macro "#check_cell_field " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [ModuleEntry.cells])
    (trusted := [Prim.globalGetT, Rules.globalCell, Rules.moduleName, spec]))

/-- F2: a global's cell is handed out only by the rule of `py.globalCell`. -/
macro "#check_cells " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Rules.globalCell])
    (trusted := [PySem.impl.py.globalCell]))

/-- F3: only these definitions read a module global through `Prim.globalGet`, `Prim.globalGetT` or
the field `PyReads.globalGet`. The `PyReads` instance at `PyM` may name `Prim.globalGet` in its
field `globalGet`, and the walk still checks its other fields. -/
macro "#check_global_reads " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Prim.globalGetT, Prim.globalGet, PyReads.globalGet])
    (trusted := [Proto.loadGlobal, Modules.sourceGlobal, Modules.globalsName, Modules.globalIsModule,
      Prim.notImplementedGlobal])
    (allowed := [instPyReadsPyMValueOfAtLeastReads]))

/-- F3: the load of a global is reached only through the rule of `py.loadGlobal`. -/
macro "#check_global_loads " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Proto.loadGlobal, Rules.loadGlobal])
    (trusted := [PySem.impl.py.loadGlobal]))

/-- Every name that `Modules.sourceGlobal` may read. -/
def sourceNames : List Modules.SourceName := [.hash, .type, .super, .notImplemented]

/-- Every `Modules.SourceName` is in `sourceNames`, so a check over `sourceNames` covers every name
that `Modules.sourceGlobal` may read. -/
private theorem mem_sourceNames (n : Modules.SourceName) : n ∈ sourceNames := by
  cases n <;> simp [sourceNames]

/-! F3: each name that `Modules.sourceGlobal` may read is a name of the `builtins` module, and so are
the names that `Modules.globalsName` and `Prim.notImplementedGlobal` read, which the two examples
tie to the definitions. -/
#guard sourceNames.all (Builtin.dictNames.contains ·.text)
#guard ["__name__", "NotImplemented"].all Builtin.dictNames.contains

example {m : Type → Type 1} {V : Type} [PyReads m V] (mod : String) :
    Modules.globalsName (m := m) mod = PyReads.globalGet mod "__name__" := rfl

example {σ : Type} [Strata.Dyn.Exec.Store σ] [Strata.Dyn.Exec.Decode σ] (mod : String) :
    Prim.notImplementedGlobal (σ := σ) mod = Prim.globalGet mod "NotImplemented" := rfl

/-- `Prim.storeAndTable` reads the world once, gives it back as it was, and hands on only the store
and the run's model table, never the world: it writes no part, and no rule can save the world
through it. -/
example {σ : Type} [Strata.Dyn.Exec.Store σ] [Strata.Dyn.Exec.Decode σ] {α : Type}
    (f : ObjStore σ → ModelTable → α) {ε : Strata.Dyn.Exec.Eff} {E : Type} [PyLang σ ε]
    (h : Handles ε E) (s : Start) {β : Type} (k : α → Strata.Dyn.Exec.Sem ε E β)
    (ke : Value → Strata.Dyn.Exec.Sem ε E β) :
    (Prim.storeAndTable f).1 h s k ke =
      Strata.Dyn.Exec.Sem.update fun w => (w, k (f (Strata.Dyn.Exec.HasPart.get w)
        (Strata.Dyn.Exec.HasPart.get w : Modules σ).models)) :=
  rfl

/-- F1, F2 and F3: only the core's tree functions write the whole world, and `Prim.storeAndTable`
names its update only to give it back as it was (the example above), so no rule saves the world and
puts it back that way. -/
macro "#check_world_writes " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Strata.Dyn.Exec.Sem.update])
    (trusted := [Strata.Dyn.Exec.Sem.bind, Strata.Dyn.Exec.Sem.instMonadStateOf,
      Strata.Dyn.Exec.callBracket, Strata.Dyn.Exec.Effects.Within, Strata.Dyn.Exec.Spec.Sat,
      Strata.Dyn.Exec.Sem.casesOn, Strata.Dyn.Exec.Sem.brecOn, Prim.storeAndTable]))

/-- F1, F2 and F3: only the world's own instances give a part of the world, so no rule takes the whole
world as a part through an instance of its own. -/
macro "#check_part_instances " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Strata.Dyn.Exec.HasPart.mk])
    (trusted := [World.instHasPart_depth, World.instHasPart_store, World.instHasPart_modules,
      World.instHasPart_handled, World.instHasPart_guard, World.instHasPart_out]))

/-! ### The Python rules pass every check -/

#check_handled_part PySem
#check_handled_setter PySem
#check_module_table PySem
#check_cell_field PySem
#check_cells PySem
#check_global_reads PySem
#check_global_loads PySem
#check_world_writes PySem
#check_part_instances PySem

/-! ### Each way around a check is rejected -/

/--
error: #py_part_writers: HandledWrite.ops reaches handledWrite (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.HandledWrite.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.handledWrite), which names PyLang.handled outside the trusted primitives
-/
#guard_msgs in
#check_handled_part HandledWrite

/--
error: #py_part_writers: InstanceWrite.ops reaches instanceWrite (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.InstanceWrite.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.instanceWrite), which names World.instHasPart_handled outside the trusted primitives
-/
#guard_msgs in
#check_handled_part InstanceWrite

/--
error: #py_part_writers: WorldWrite.ops reaches worldWrite (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.WorldWrite.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.worldWrite), which names World.mk outside the trusted primitives
-/
#guard_msgs in
#check_handled_part WorldWrite

/--
error: #py_part_writers: SetterCall.ops reaches setterCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.SetterCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.setterCall), which names Prim.setHandled outside the trusted primitives
-/
#guard_msgs in
#check_handled_setter SetterCall

/--
error: #py_part_writers: FieldCall.ops reaches fieldCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.FieldCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.fieldCall), which names PyWrites.setHandled outside the trusted primitives
-/
#guard_msgs in
#check_handled_setter FieldCall

/--
error: #py_part_writers: WorldCell.ops reaches worldCell (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.WorldCell.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.worldCell), which names ModuleEntry.cells outside the trusted primitives
-/
#guard_msgs in
#check_cell_field WorldCell

/--
error: #py_part_writers: CellTake.ops reaches cellTake (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.CellTake.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.cellTake), which names Rules.globalCell outside the trusted primitives
-/
#guard_msgs in
#check_cells CellTake

/--
error: #py_part_writers: Restore.ops reaches restore (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.Restore.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.restore), which names Strata.Dyn.Exec.Sem.update outside the trusted primitives
-/
#guard_msgs in
#check_world_writes Restore

/--
error: #py_part_writers: TableErase.ops reaches tableErase (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.TableErase.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.tableErase), which names PyLang.modules outside the trusted primitives
-/
#guard_msgs in
#check_module_table TableErase

/--
error: #py_part_writers: WholeWorld.ops reaches wholeWorld (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.WholeWorld.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.wholeWorld), which names Strata.Dyn.Exec.HasPart.mk outside the trusted primitives
-/
#guard_msgs in
#check_part_instances WholeWorld

/--
error: #py_part_writers: PrimRead.ops reaches primRead (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.PrimRead.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.primRead), which names Prim.globalGet outside the trusted primitives
-/
#guard_msgs in
#check_global_reads PrimRead

/--
error: #py_part_writers: FieldRead.ops reaches fieldRead (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.FieldRead.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.fieldRead), which names PyReads.globalGet outside the trusted primitives
-/
#guard_msgs in
#check_global_reads FieldRead

/--
error: #py_part_writers: LoadCall.ops reaches loadCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.LoadCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.loadCall), which names Proto.loadGlobal outside the trusted primitives
-/
#guard_msgs in
#check_global_loads LoadCall

/--
error: #py_part_writers: CellRead.ops reaches cellRead (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.CellRead.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.cellRead), which names Prim.globalGetT outside the trusted primitives
-/
#guard_msgs in
#check_global_reads CellRead

/--
error: #py_part_writers: RuleCall.ops reaches ruleCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.RuleCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.ruleCall), which names Rules.loadGlobal outside the trusted primitives
-/
#guard_msgs in
#check_global_loads RuleCall
