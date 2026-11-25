/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Admission.ModelResolve
public import Std.Data.HashMap

set_option autoImplicit false

/-! # The admission pass: the MRO of PySpec model classes

CPython's C3 order of the bases of a class (its MRO), for classes of a model set and of the
standard library. A standard-library class has its real bases, CPython 3.12's `__bases__`, from
`stdBases`. A model class has the bases that its model names, which may leave out a library base
that has no model. So the MRO is the library's only by a trusted assumption: the model's MRO,
restricted to the classes that the model names (model classes and standard-library classes),
equals the library's MRO restricted to the same classes (`faithful-models`, docs/PythonToDyn.md
§6.10). A class with a standard-library base outside `stdBases` gets no MRO, and the rule
`model-names` rejects every use of it (`Models.classDenials`).
`StrataPythonTestExtra/ModelMroTest.lean` checks `stdBases` and the MROs of many small model sets
against CPython.
-/

namespace StrataPython.Admission.Model

open StrataPython.Specs

public section

/-- A class of an MRO. -/
inductive ClassNode where
  /-- A class of the model set, by its module and its path in the module. -/
  | model (module : String) (path : Array String)
  /-- A class that the model set doesn't give, such as `builtins.Exception`, by its full name. -/
  | std (name : String)
deriving Inhabited, BEq, Hashable, Repr

/-- The class `object`. -/
def objectNode : ClassNode := .std "builtins.object"

/-- The node of a base that the table `t` resolves. -/
def Table.baseNode (t : Table) (b : PythonIdent) : ClassNode :=
  match t.classOf? b with
  | some c => .model c.module c.path
  | none => .std (toString b)

/-- Whether the standard-library class `n` (by full name) has a metaclass other than `type`:
`abc.ABC` and the classes of `collections.abc` have `abc.ABCMeta`, and `typing.Protocol` has
`typing._ProtocolMeta`. Their `__instancecheck__` and `__subclasscheck__` decide `isinstance`
and `issubclass` on their subclasses, e.g. through `ABCMeta.register`, or raise for a protocol
that isn't `@runtime_checkable`. -/
def stdHasMetaclass (n : String) : Bool :=
  n == "abc.ABC" || n == "typing.Protocol" || n.startsWith "collections.abc."

/-- The direct bases of each standard-library class that a model class may name, as CPython 3.12
gives them (`__bases__`), by full name: every class of `builtins`, `typing.Protocol`,
`typing.Generic`, `abc.ABC` and the classes of `collections.abc`, with all their bases. -/
def stdBases : Std.HashMap String (Array String) := .ofList [
  ("abc.ABC", #["builtins.object"]),
  ("builtins.ArithmeticError", #["builtins.Exception"]),
  ("builtins.AssertionError", #["builtins.Exception"]),
  ("builtins.AttributeError", #["builtins.Exception"]),
  ("builtins.BaseException", #["builtins.object"]),
  ("builtins.BaseExceptionGroup", #["builtins.BaseException"]),
  ("builtins.BlockingIOError", #["builtins.OSError"]),
  ("builtins.BrokenPipeError", #["builtins.ConnectionError"]),
  ("builtins.BufferError", #["builtins.Exception"]),
  ("builtins.BytesWarning", #["builtins.Warning"]),
  ("builtins.ChildProcessError", #["builtins.OSError"]),
  ("builtins.ConnectionAbortedError", #["builtins.ConnectionError"]),
  ("builtins.ConnectionError", #["builtins.OSError"]),
  ("builtins.ConnectionRefusedError", #["builtins.ConnectionError"]),
  ("builtins.ConnectionResetError", #["builtins.ConnectionError"]),
  ("builtins.DeprecationWarning", #["builtins.Warning"]),
  ("builtins.EOFError", #["builtins.Exception"]),
  ("builtins.EncodingWarning", #["builtins.Warning"]),
  ("builtins.Exception", #["builtins.BaseException"]),
  ("builtins.ExceptionGroup", #["builtins.BaseExceptionGroup", "builtins.Exception"]),
  ("builtins.FileExistsError", #["builtins.OSError"]),
  ("builtins.FileNotFoundError", #["builtins.OSError"]),
  ("builtins.FloatingPointError", #["builtins.ArithmeticError"]),
  ("builtins.FutureWarning", #["builtins.Warning"]),
  ("builtins.GeneratorExit", #["builtins.BaseException"]),
  ("builtins.ImportError", #["builtins.Exception"]),
  ("builtins.ImportWarning", #["builtins.Warning"]),
  ("builtins.IndentationError", #["builtins.SyntaxError"]),
  ("builtins.IndexError", #["builtins.LookupError"]),
  ("builtins.InterruptedError", #["builtins.OSError"]),
  ("builtins.IsADirectoryError", #["builtins.OSError"]),
  ("builtins.KeyError", #["builtins.LookupError"]),
  ("builtins.KeyboardInterrupt", #["builtins.BaseException"]),
  ("builtins.LookupError", #["builtins.Exception"]),
  ("builtins.MemoryError", #["builtins.Exception"]),
  ("builtins.ModuleNotFoundError", #["builtins.ImportError"]),
  ("builtins.NameError", #["builtins.Exception"]),
  ("builtins.NotADirectoryError", #["builtins.OSError"]),
  ("builtins.NotImplementedError", #["builtins.RuntimeError"]),
  ("builtins.OSError", #["builtins.Exception"]),
  ("builtins.OverflowError", #["builtins.ArithmeticError"]),
  ("builtins.PendingDeprecationWarning", #["builtins.Warning"]),
  ("builtins.PermissionError", #["builtins.OSError"]),
  ("builtins.ProcessLookupError", #["builtins.OSError"]),
  ("builtins.RecursionError", #["builtins.RuntimeError"]),
  ("builtins.ReferenceError", #["builtins.Exception"]),
  ("builtins.ResourceWarning", #["builtins.Warning"]),
  ("builtins.RuntimeError", #["builtins.Exception"]),
  ("builtins.RuntimeWarning", #["builtins.Warning"]),
  ("builtins.StopAsyncIteration", #["builtins.Exception"]),
  ("builtins.StopIteration", #["builtins.Exception"]),
  ("builtins.SyntaxError", #["builtins.Exception"]),
  ("builtins.SyntaxWarning", #["builtins.Warning"]),
  ("builtins.SystemError", #["builtins.Exception"]),
  ("builtins.SystemExit", #["builtins.BaseException"]),
  ("builtins.TabError", #["builtins.IndentationError"]),
  ("builtins.TimeoutError", #["builtins.OSError"]),
  ("builtins.TypeError", #["builtins.Exception"]),
  ("builtins.UnboundLocalError", #["builtins.NameError"]),
  ("builtins.UnicodeDecodeError", #["builtins.UnicodeError"]),
  ("builtins.UnicodeEncodeError", #["builtins.UnicodeError"]),
  ("builtins.UnicodeError", #["builtins.ValueError"]),
  ("builtins.UnicodeTranslateError", #["builtins.UnicodeError"]),
  ("builtins.UnicodeWarning", #["builtins.Warning"]),
  ("builtins.UserWarning", #["builtins.Warning"]),
  ("builtins.ValueError", #["builtins.Exception"]),
  ("builtins.Warning", #["builtins.Exception"]),
  ("builtins.ZeroDivisionError", #["builtins.ArithmeticError"]),
  ("builtins.bool", #["builtins.int"]),
  ("builtins.bytearray", #["builtins.object"]),
  ("builtins.bytes", #["builtins.object"]),
  ("builtins.classmethod", #["builtins.object"]),
  ("builtins.complex", #["builtins.object"]),
  ("builtins.dict", #["builtins.object"]),
  ("builtins.enumerate", #["builtins.object"]),
  ("builtins.filter", #["builtins.object"]),
  ("builtins.float", #["builtins.object"]),
  ("builtins.frozenset", #["builtins.object"]),
  ("builtins.int", #["builtins.object"]),
  ("builtins.list", #["builtins.object"]),
  ("builtins.map", #["builtins.object"]),
  ("builtins.memoryview", #["builtins.object"]),
  ("builtins.object", #[]),
  ("builtins.property", #["builtins.object"]),
  ("builtins.range", #["builtins.object"]),
  ("builtins.reversed", #["builtins.object"]),
  ("builtins.set", #["builtins.object"]),
  ("builtins.slice", #["builtins.object"]),
  ("builtins.staticmethod", #["builtins.object"]),
  ("builtins.str", #["builtins.object"]),
  ("builtins.super", #["builtins.object"]),
  ("builtins.tuple", #["builtins.object"]),
  ("builtins.type", #["builtins.object"]),
  ("builtins.zip", #["builtins.object"]),
  ("collections.abc.AsyncGenerator", #["collections.abc.AsyncIterator"]),
  ("collections.abc.AsyncIterable", #["builtins.object"]),
  ("collections.abc.AsyncIterator", #["collections.abc.AsyncIterable"]),
  ("collections.abc.Awaitable", #["builtins.object"]),
  ("collections.abc.Buffer", #["builtins.object"]),
  ("collections.abc.ByteString", #["collections.abc.Sequence"]),
  ("collections.abc.Callable", #["builtins.object"]),
  ("collections.abc.Collection", #["collections.abc.Sized", "collections.abc.Iterable", "collections.abc.Container"]),
  ("collections.abc.Container", #["builtins.object"]),
  ("collections.abc.Coroutine", #["collections.abc.Awaitable"]),
  ("collections.abc.Generator", #["collections.abc.Iterator"]),
  ("collections.abc.Hashable", #["builtins.object"]),
  ("collections.abc.ItemsView", #["collections.abc.MappingView", "collections.abc.Set"]),
  ("collections.abc.Iterable", #["builtins.object"]),
  ("collections.abc.Iterator", #["collections.abc.Iterable"]),
  ("collections.abc.KeysView", #["collections.abc.MappingView", "collections.abc.Set"]),
  ("collections.abc.Mapping", #["collections.abc.Collection"]),
  ("collections.abc.MappingView", #["collections.abc.Sized"]),
  ("collections.abc.MutableMapping", #["collections.abc.Mapping"]),
  ("collections.abc.MutableSequence", #["collections.abc.Sequence"]),
  ("collections.abc.MutableSet", #["collections.abc.Set"]),
  ("collections.abc.Reversible", #["collections.abc.Iterable"]),
  ("collections.abc.Sequence", #["collections.abc.Reversible", "collections.abc.Collection"]),
  ("collections.abc.Set", #["collections.abc.Collection"]),
  ("collections.abc.Sized", #["builtins.object"]),
  ("collections.abc.ValuesView", #["collections.abc.MappingView", "collections.abc.Collection"]),
  ("typing.Generic", #["builtins.object"]),
  ("typing.Protocol", #["typing.Generic"])]

/-- The bases of a class, given the bases that its declaration lists (`none` for a class that
is not known): `object` for a class that lists none. A standard-library class has its bases from
`stdBases`, and one outside it has none known. -/
def ClassNode.basesIn (listed : ClassNode → Option (Array ClassNode)) : ClassNode → Option (Array ClassNode)
  | .std n => (stdBases[n]?).map (·.map .std)
  | n => (listed n).map fun bs => if bs.isEmpty then #[objectNode] else bs

/-- CPython's C3 merge of the lists `ls`, or `none` where it fails. Each step removes the chosen
class from every list that holds it, so the total length shrinks by at least one, and `fuel` at
least that length is enough. -/
def c3Merge : Nat → List (List ClassNode) → Option (List ClassNode)
  | 0, _ => none
  | fuel + 1, ls =>
    let ls := ls.filter (!·.isEmpty)
    if ls.isEmpty then some [] else
    let good (l : List ClassNode) : Option ClassNode := match l with
      | h :: _ => if ls.any (·.tail.contains h) then none else some h
      | [] => none
    match ls.findSome? good with
    | none => none
    | some h => (h :: ·) <$> c3Merge fuel (ls.map (·.filter (· != h)))

/-- The MROs computed so far. -/
abbrev MroCache := Std.HashMap ClassNode (Option (List ClassNode))

/-- The MRO of `n`, with the bases that `bases` gives, or `none` where CPython's computation
fails or `fuel`, a bound on the depth of the class hierarchy, runs out. -/
def linearize (bases : ClassNode → Option (Array ClassNode)) :
    Nat → ClassNode → StateM MroCache (Option (List ClassNode))
  | 0, _ => pure none
  | fuel + 1, n => do
    if let some r := (← get)[n]? then return r
    let r ← match bases n with
      | none => pure none
      | some bs => do
        let mros ← bs.toList.mapM (linearize bases fuel)
        match mros.mapM id with
        | none => pure none
        | some ls =>
          let lists := ls ++ [bs.toList]
          pure ((n :: ·) <$> c3Merge (lists.foldl (· + ·.length) 1) lists)
    modify (·.insert n r)
    return r

/-- The model classes of the table `t`: the top-level ones, then the nested ones. -/
def Table.classes (t : Table) : Array ModelClass :=
  let top := t.modules.foldl (init := #[]) fun acc (_, names) =>
    names.foldl (init := acc) fun acc (_, e) => match e with
      | .cls c => acc.push c
      | _ => acc
  top ++ t.nested.map (·.2)

end -- public section

end StrataPython.Admission.Model
