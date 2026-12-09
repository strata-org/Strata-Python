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
instruction. Four facts about the Python rules make that keep every run, and these checks pin them:

* **F1.** Only `py.pushExcInfo`, `py.pushPending` and `py.popExcept` change the exception being
  handled. Every definition that the rules reach reads and writes the `Handled` part only through
  `Prim.handledGet` and `Prim.setHandled`, never through the world's constructor. `writesRecord`
  builds the record of the primitives that a rule may write with, and its field `setHandled` is
  `Prim.setHandled`; no other definition names `Prim.setHandled`, and only the rules of the three
  operations take that field. So a call changes the exception being handled only through the push
  and pop instructions of the body it runs.
* **F2.** A module global changes only through its module's namespace dict. Only
  `Prim.moduleAddEntry` changes the module table, and it never removes or replaces an entry: it adds
  a module that the table lacks. Only `Prim.moduleAdd`, which adds a module with no dict, and
  `Prim.moduleDict`, which adds a translated module with the empty dict that it has just made, call
  it. Only `Prim.moduleDict` and `Prim.moduleDictId?` take a dict out of a module's entry, and of
  those only `Prim.moduleDict` gives the dict to the program, through the rule of `py.moduleDict`;
  `Prim.moduleDictId?` is read only by `Prim.moduleGlobal` and `Prim.notImplementedGlobal`. So a
  program writes a global only by an operation on the dict that `py.moduleDict` gave it.
* **F3.** Apart from the rule of `py.loadGlobal`, a rule reads a global of the script's own module
  in three cases only: when its name is a name of the `builtins` module, to test whether its value
  is a given module, and when the program imports `__main__` or reads an attribute of the module
  object that this import gives it (F4). By F2's checks, a global's value is read out of its
  module's dict only by `Prim.moduleGlobal`, by `Prim.notImplementedGlobal` (which reads
  `NotImplemented`), and by the program through the dict that `py.moduleDict` gave it.
  Apart from the field `globalGet` of the `PyReads` instance at `PyM`, only these definitions name
  `Prim.moduleGlobal`, `Prim.moduleDictId?` or the field `PyReads.globalGet`:
  * `Proto.loadGlobal`, which only the rule of `py.loadGlobal` reaches;
  * `Modules.sourceGlobal`, whose names are a `Modules.SourceName`, each a name of the `builtins`
    module (the `#guard` on `sourceNames`);
  * `Modules.globalsName`, `Rules.moduleName` and `Prim.notImplementedGlobal`, which read `__name__`
    and `NotImplemented`;
  * `Modules.globalIsModule`, which gives only whether the global is the module of a given name;
  * `Proto.translatedModuleAttr`, an attribute read of a translated module's object, and
    `Proto.mainImportGaps`, the tests of the import of `__main__` for `__spec__`, `__getattr__` and
    `__path__`. Only `Proto.getAttrCore` names the first, and only `Proto.importOne` the second.
* **F4.** Only the import of `__main__` gives the program a translated module's object. Only the
  rules of `py.importModule` and `py.importFrom` reach `Proto.importOne`, `Proto.importModule` and
  `Proto.importFrom`. Only `Prim.modulesGet` reads the module table's entries (F2;
  `Prim.storeAndTable` reads only its model table), and it is named only by the primitives of F2 and
  by the field `moduleGet` of the `PyReads` instance at `PyM`. That field is
  named only by `Proto.importOne`, which gives a translated module's object only for `__main__`, and
  by definitions that give the program no translated module's object: `Modules.modelGlobal`,
  `Modules.builtinsUnchanged`, `Modules.modelClass?` and `Modules.checkStrAnnotation` read modules
  that a piece made, `Modules.globalIsModule` and `Proto.translatedModuleAttr` test a module's
  identity, `Modules.moduleLoaded` tests that the table has a module, `Prim.modelTable` reads only
  the run's model table, and `Proto.submoduleOf` gives only a made module and stops with a gap on
  any other module. The inlining stage and the comprehension-effects check refuse a script that
  names its own module in an import, and the run's start refuses an adapters' module that names it
  or holds a code pointer to a function outside its own module (`adaptersNameProgram?`). So a
  program that both checks accept, in a run that the start accepts, never reaches the reads of F3's
  third case.
* All four rest on no rule saving the whole world and putting it back: only the core's own tree
  functions write the whole world, and only the world's own instances give a part of it.

Each check walks every definition that an operation of the table reaches, outside the trusted
names (`#py_part_writers`), so that one of them that reaches the part, the setter, the field or the
dict outside the trusted names fails it. Each check also rejects a list of operations that gets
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

/-- A module's dict taken by another rule, through the class field. -/
def dictTake : Sem ε E Unit :=
  runTotalFree "x" #[] (PyReads.moduleDict "__main__" : PyM σ .reads true Value) *> pure ()
def DictTake.ops : List (Sem ε E Unit) := [dictTake (σ := σ)]

/-- A module's dict taken by another rule, through the primitive. -/
def primDict : Sem ε E Unit := runTotalFree "x" #[] (Prim.moduleDict (σ := σ) "__main__") *> pure ()
def PrimDict.ops : List (Sem ε E Unit) := [primDict (σ := σ)]

/-- The rule of `py.moduleDict` run by another rule. -/
def ruleDict : Sem ε E Unit := Rules.moduleDict (σ := σ) "__main__" *> pure ()
def RuleDict.ops : List (Sem ε E Unit) := [ruleDict (σ := σ)]

/-- A module added with a dict that another rule chooses. -/
def entryAdd : Sem ε E Unit := runTotalFree "x" #[] (Prim.moduleAddEntry (σ := σ) "m" 5 (some 6))
def EntryAdd.ops : List (Sem ε E Unit) := [entryAdd (σ := σ)]

/-- A global read through the primitive, outside the trusted readers. -/
def primRead : Sem ε E Unit := runTotalFree "x" #[] (Prim.moduleGlobal (σ := σ) "m" "g") *> pure ()
def PrimRead.ops : List (Sem ε E Unit) := [primRead (σ := σ)]

/-- A global read through the class field, outside the trusted readers. -/
def fieldRead : Sem ε E Unit :=
  runTotalFree "x" #[] (PyReads.globalGet "m" "g" : PyM σ .reads true (Option Value)) *> pure ()
def FieldRead.ops : List (Sem ε E Unit) := [fieldRead (σ := σ)]

/-- The load of a global, by a name that another rule chooses. -/
def loadCall : Sem ε E Unit :=
  runTotalFree "x" #[] (Proto.loadGlobal (m := PyM σ .calls true) "m" "g") *> pure ()
def LoadCall.ops : List (Sem ε E Unit) := [loadCall (σ := σ)]

/-- A module's dict found through the primitive that the trusted readers share. -/
def dictIdRead : Sem ε E Unit := runTotalFree "x" #[] (Prim.moduleDictId? (σ := σ) "m") *> pure ()
def DictIdRead.ops : List (Sem ε E Unit) := [dictIdRead (σ := σ)]

/-- The rule of `py.loadGlobal` run by another rule, with a name that it chooses. -/
def ruleCall (err : Target E [Value]) : Sem ε E Unit := Rules.loadGlobal (σ := σ) "m" "g" err *> pure ()
def RuleCall.ops (err : Target E [Value]) : List (Sem ε E Unit) := [ruleCall (σ := σ) err]

/-- The script's module object taken out of the module table by another rule. -/
def tableObject : Sem ε E Unit :=
  runTotalFree "x" #[] (do
    let ms ← Prim.modulesGet (σ := σ)
    pure ((ms.map["__main__"]?).map fun e => Value.obj e.obj)) *> pure ()
def TableObject.ops : List (Sem ε E Unit) := [tableObject (σ := σ)]

/-- The script's module object taken by another rule, through the class field. -/
def fieldObject : Sem ε E Unit :=
  runTotalFree "x" #[] (PyReads.moduleGet "__main__" : PyM σ .reads true (Option Value)) *> pure ()
def FieldObject.ops : List (Sem ε E Unit) := [fieldObject (σ := σ)]

/-- The import of the script's module, run by another rule. -/
def importCall : Sem ε E Unit :=
  runTotalFree "x" #[] (Proto.importOne (m := PyM σ .calls true) "__main__" true false) *> pure ()
def ImportCall.ops : List (Sem ε E Unit) := [importCall (σ := σ)]

/-- The rule of `py.importModule` run by another rule. -/
def importRule (err : Target E [Value]) : Sem ε E Unit :=
  Rules.importModule (σ := σ) "__main__" err *> pure ()
def ImportRule.ops (err : Target E [Value]) : List (Sem ε E Unit) := [importRule (σ := σ) err]

/-- The attribute read of a translated module, on a value that another rule chooses. -/
def attrCall : Sem ε E Unit :=
  runTotalFree "x" #[]
    (Proto.translatedModuleAttr (m := PyM σ .reads true) Value.none "__main__" "g") *> pure ()
def AttrCall.ops : List (Sem ε E Unit) := [attrCall (σ := σ)]

/-- The import tests of `__main__`, run by another rule. -/
def gapsCall : Sem ε E Unit :=
  runTotalFree "x" #[] (Proto.mainImportGaps (m := PyM σ .reads true) "__main__" true)
def GapsCall.ops : List (Sem ε E Unit) := [gapsCall (σ := σ)]

/-- A module's entry removed from the table, so that the next `py.moduleDict` makes a new dict. -/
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

/-- A module's dict read through the entry's field, at the concrete world. -/
def worldDict : Sem (BEff σ []) E (Option ObjId) :=
  .update fun (w : World σ) => (w, .ret ((w.modules.map["m"]?).bind fun e => e.dict))
def WorldDict.ops : List (Sem (BEff σ []) E Unit) := [worldDict (σ := σ) *> pure ()]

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

/-- F2: the module table is changed only by `Prim.moduleAddEntry`, and read only by
`Prim.modulesGet` and by `Prim.storeAndTable`, which reads the run's model table with the store, in
one read of the world (the example below). -/
macro "#check_module_table " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [World.instHasPart_modules, PyLang.modules])
    (trusted := [Prim.moduleAddEntry, Prim.modulesGet, Prim.storeAndTable]))

/-- F2: only `Prim.moduleAdd`, with no dict, and `Prim.moduleDict`, with the dict that it has just
made, add an entry to the module table. -/
macro "#check_entry_adds " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Prim.moduleAddEntry])
    (trusted := [Prim.moduleAdd, Prim.moduleDict]))

/-- F2: only these two take a dict out of a module's entry, whatever route gave them the table:
`Prim.moduleDict` gives the dict, and `Prim.moduleDictId?` finds it for the trusted readers. -/
macro "#check_dict_field " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [ModuleEntry.dict])
    (trusted := [Prim.moduleDict, Prim.moduleDictId?, spec]))

/-- F2: a module's dict is handed out only by the rule of `py.moduleDict`. The `PyReads` instance at
`PyM` may name `Prim.moduleDict` in its field `moduleDict`, and the walk still checks its other
fields. -/
macro "#check_module_dicts " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Rules.moduleDict, Prim.moduleDict, PyReads.moduleDict])
    (trusted := [PySem.impl.py.moduleDict])
    (allowed := [instPyReadsPyMValueOfAtLeastReads]))

/-- F3: only these definitions read a module global through `Prim.moduleGlobal`,
`Prim.moduleDictId?` or the field `PyReads.globalGet`. The `PyReads` instance at `PyM` may name
`Prim.moduleGlobal` in its field `globalGet`, and the walk still checks its other fields. -/
macro "#check_global_reads " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Prim.moduleGlobal, Prim.moduleDictId?, PyReads.globalGet])
    (trusted := [Proto.loadGlobal, Modules.sourceGlobal, Modules.globalsName, Modules.globalIsModule,
      Rules.moduleName, Prim.notImplementedGlobal, Proto.translatedModuleAttr, Proto.mainImportGaps])
    (allowed := [instPyReadsPyMValueOfAtLeastReads]))

/-- F4: the module table's entries, and so a module's object, are taken out of the table only by
the primitives of F2 and the field `moduleGet` of the `PyReads` instance at `PyM`, which only these
definitions name. The instance may name `Prim.modulesGet` in that field, and the walk still checks
its other fields. -/
macro "#check_module_objects " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Prim.modulesGet, PyReads.moduleGet])
    (trusted := [Prim.moduleAdd, Prim.moduleAddEntry, Prim.moduleDict, Prim.moduleDictId?,
      Proto.importOne, Modules.modelGlobal, Modules.builtinsUnchanged, Modules.modelClass?,
      Modules.checkStrAnnotation, Modules.globalIsModule, Proto.translatedModuleAttr,
      Modules.moduleLoaded, Prim.modelTable, Proto.submoduleOf])
    (allowed := [instPyReadsPyMValueOfAtLeastReads]))

/-- F4: the imports are reached only through the rules of `py.importModule` and `py.importFrom`. -/
macro "#check_imports " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Proto.importOne, Proto.importModule, Proto.importFrom, Rules.importModule,
      Rules.importFrom])
    (trusted := [PySem.impl.py.importModule, PySem.impl.py.importFrom]))

/-- F3 and F4: only `Proto.getAttrCore` names `Proto.translatedModuleAttr`. The other checks still
walk `Proto.getAttrCore`. -/
macro "#check_attr_reader " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Proto.translatedModuleAttr])
    (trusted := [Proto.getAttrCore]))

/-- F3 and F4: only `Proto.importOne` names `Proto.mainImportGaps`. -/
macro "#check_import_tests " t:ident : command => `(command|
  #py_part_writers $t (lang := PyLang)
    (forbidden := [Proto.mainImportGaps])
    (trusted := [Proto.importOne]))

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
the names that `Modules.globalsName`, `Rules.moduleName` and `Prim.notImplementedGlobal` read, which
the three examples tie to the definitions. -/
#guard sourceNames.all (Builtin.dictNames.contains ·.text)
#guard ["__name__", "NotImplemented"].all Builtin.dictNames.contains

example {m : Type → Type 1} {V : Type} [PyReads m V] (mod : String) :
    Modules.globalsName (m := m) mod = PyReads.globalGet mod "__name__" := rfl

example {σ : Type} [Strata.Dyn.Exec.Store σ] [Strata.Dyn.Exec.Decode σ] (mod : String) :
    Rules.moduleName (σ := σ) mod = (·.getD .none) <$> Prim.moduleGlobal mod "__name__" := rfl

example {σ : Type} [Strata.Dyn.Exec.Store σ] [Strata.Dyn.Exec.Decode σ] (mod : String) :
    Prim.notImplementedGlobal (σ := σ) mod = (do
      let some d ← Prim.moduleDictId? mod | return some none
      let some t ← Prim.plainDict? d | return none
      return some (match t.strEntry? "NotImplemented" with
        | some (.undef _) => none
        | v => v)) := rfl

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
#check_entry_adds PySem
#check_dict_field PySem
#check_module_dicts PySem
#check_global_reads PySem
#check_global_loads PySem
#check_module_objects PySem
#check_imports PySem
#check_attr_reader PySem
#check_import_tests PySem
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
error: #py_part_writers: WorldDict.ops reaches worldDict (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.WorldDict.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.worldDict), which names ModuleEntry.dict outside the trusted primitives
-/
#guard_msgs in
#check_dict_field WorldDict

/--
error: #py_part_writers: DictTake.ops reaches dictTake (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.DictTake.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.dictTake), which names PyReads.moduleDict outside the trusted primitives
-/
#guard_msgs in
#check_module_dicts DictTake

/--
error: #py_part_writers: PrimDict.ops reaches primDict (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.PrimDict.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.primDict), which names Prim.moduleDict outside the trusted primitives
-/
#guard_msgs in
#check_module_dicts PrimDict

/--
error: #py_part_writers: RuleDict.ops reaches ruleDict (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.RuleDict.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.ruleDict), which names Rules.moduleDict outside the trusted primitives
-/
#guard_msgs in
#check_module_dicts RuleDict

/--
error: #py_part_writers: EntryAdd.ops reaches entryAdd (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.EntryAdd.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.entryAdd), which names Prim.moduleAddEntry outside the trusted primitives
-/
#guard_msgs in
#check_entry_adds EntryAdd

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

-- The model-table walk of `TableCert.lean` refuses it too: it makes a module table other than
-- through `Modules.addNew`.
/--
error: #py_part_writers: TableErase.ops reaches tableErase (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.TableErase.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.tableErase), which names Modules.mk outside the trusted primitives
-/
#guard_msgs in
#py_part_writers TableErase (lang := PyLang) (forbidden := [Modules.mk]) (trusted := [Modules.addNew])

/--
error: #py_part_writers: WholeWorld.ops reaches wholeWorld (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.WholeWorld.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.wholeWorld), which names Strata.Dyn.Exec.HasPart.mk outside the trusted primitives
-/
#guard_msgs in
#check_part_instances WholeWorld

/--
error: #py_part_writers: PrimRead.ops reaches primRead (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.PrimRead.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.primRead), which names Prim.moduleGlobal outside the trusted primitives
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
error: #py_part_writers: DictIdRead.ops reaches dictIdRead (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.DictIdRead.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.dictIdRead), which names Prim.moduleDictId? outside the trusted primitives
-/
#guard_msgs in
#check_global_reads DictIdRead

/--
error: #py_part_writers: RuleCall.ops reaches ruleCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.RuleCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.ruleCall), which names Rules.loadGlobal outside the trusted primitives
-/
#guard_msgs in
#check_global_loads RuleCall

/--
error: #py_part_writers: TableObject.ops reaches tableObject (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.TableObject.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.tableObject), which names Prim.modulesGet outside the trusted primitives
-/
#guard_msgs in
#check_module_objects TableObject

/--
error: #py_part_writers: FieldObject.ops reaches fieldObject (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.FieldObject.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.fieldObject), which names PyReads.moduleGet outside the trusted primitives
-/
#guard_msgs in
#check_module_objects FieldObject

/--
error: #py_part_writers: ImportCall.ops reaches importCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.ImportCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.importCall), which names Proto.importOne outside the trusted primitives
-/
#guard_msgs in
#check_imports ImportCall

/--
error: #py_part_writers: ImportRule.ops reaches importRule (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.ImportRule.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.importRule), which names Rules.importModule outside the trusted primitives
-/
#guard_msgs in
#check_imports ImportRule

/--
error: #py_part_writers: AttrCall.ops reaches attrCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.AttrCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.attrCall), which names Proto.translatedModuleAttr outside the trusted primitives
-/
#guard_msgs in
#check_attr_reader AttrCall

/--
error: #py_part_writers: GapsCall.ops reaches gapsCall (_private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.GapsCall.ops → _private.StrataPythonTest.Dyn.Sem.InlineFactsTest.0.StrataPython.Dyn.Sem.InlineFactsTest.gapsCall), which names Proto.mainImportGaps outside the trusted primitives
-/
#guard_msgs in
#check_import_tests GapsCall
