/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Lookup
public import StrataPython.Dyn.Sem.Hash

set_option autoImplicit false

/-!
# Operators

Generic over the record of primitives, CPython 3.12's operators on the built-in immediates and
lists:

* `binaryOp`: the numbers (through `numBinary`), and `+` and `*` of `str`, `bytes`, `tuple` and
  `list` (`|` of two dicts and the operators of two sets are in `Proto/Containers.lean`);
* `unaryOp`, `truthy` and `notOp`;
* `richCompare`: the numbers (through `numCompare`), `str`, `bytes`, and `tuple` and `list` member
  by member (each member compared with the identity shortcut), `==` and `!=` of dicts entry by
  entry, sets by the subset order, and `==` and `!=` of values of two other kinds by identity.

A user object or a dict view goes through its type's dunders, in the order of CPython's slots. Any
other case raises CPython's `TypeError`, with its message, and an object of a built-in type whose
operators are not modelled yet (a `bytearray`, for example) stops with a gap. A comparison of nested
tuples counts its depth, as CPython's C recursion count does, and stops with a gap before CPython's
limit.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

/-- The depth of nested tuples that a hash follows (`hashN`), where it stops with a gap.  CPython
hashes nested tuples until its C recursion limit; nested comparisons count toward that limit
through `cDepthLimit` instead. -/
def compareDepth : Nat := 900

/-- The symbol of a binary operator in CPython's messages. -/
def binSymbol : Arith.BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .trueDiv => "/" | .floorDiv => "//" | .mod => "%"
  | .pow => "** or pow()" | .lshift => "<<" | .rshift => ">>" | .and => "&" | .or => "|"
  | .xor => "^"

/-- The symbol of an in-place operator in CPython's messages. -/
def inplaceSymbol : Arith.BinOp → String
  | .pow => "**="
  | op => binSymbol op ++ "="

/-- The symbol of a unary operator in CPython's messages. -/
def unarySymbol : Arith.UnaryOp → String
  | .neg => "unary -" | .pos => "unary +" | .invert => "unary ~" | .abs => "abs()"

/-- The symbol of a comparison in CPython's messages. -/
def cmpSymbol : Arith.CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The comparison with its operands swapped: `a < b` is `b > a`. -/
def Arith.CmpOp.swap : Arith.CmpOp → Arith.CmpOp
  | .eq => .eq | .ne => .ne | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le

/-- Whether `op` holds for the order `o` of two values. -/
def holdsOrd (op : Arith.CmpOp) (o : Ordering) : Bool := op.holds (some o)

/-- The order of two arrays by `cmp` of their members, then by their sizes. -/
def lexOrd {α : Type} (cmp : α → α → Ordering) (xs ys : Array α) : Ordering :=
  let rec go : List α → List α → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys => match cmp x y with
      | .eq => go xs ys
      | o => o
  go xs.toList ys.toList

section
variable {m : Type → Type 1} {V : Type}

/-- Whether `v` is an object whose type isn't built in. -/
def isUserObject [PyReads m V] (v : V) : m Bool := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return false
  return !((← PyPure.immView (← PyReads.classOf v)) matches some (.builtin _))

/-- Whether `v`'s operators are its type's dunders: a user object, or a dict view
(`isTableDispatched`). -/
def dunderDispatched [PyReads m V] (v : V) : m Bool := do
  return (← isUserObject v) || (← isTableDispatched v)

/-- A gap if either operand is a user object. -/
def userCheck [PyReads m V] (a b : V) : m Unit := do
  if (← isUserObject a) || (← isUserObject b) then PyPure.gap userGap

/-- The built-in types whose instances keep `object`'s `__eq__`, `__hash__` and `__bool__`: they
compare and hash by identity and are true. -/
def hashesByAddr (b : Builtin) : Bool :=
  b.info.mro.contains .«BaseException» ||
  ["object", "type", "function", "module", "property", "classmethod", "staticmethod",
    "super"].contains b.info.name

/-- The elements of `v` if it is a list. -/
def listOf? [PyReads m V] (v : V) : m (Option (Array V)) := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return none
  return (← PyReads.listView v).map (·.1)

/-- The class of `v` if `v` is an object whose class is built in. -/
def builtinClass? [PyReads m V] (v : V) : m (Option Builtin) := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return none
  match ← PyPure.immView (← PyReads.classOf v) with
  | some (.builtin b) => pure (some b)
  | _ => pure none

/-- The built-in type that `v` is an instance of, or whose subclass's instance `v` is: the first
built-in type of the MRO of `v`'s class. -/
def builtinBase? [PyReads m V] (v : V) : m (Option Builtin) := do
  let t ← PyReads.classOf v
  if let some (.builtin b) ← PyPure.immView t then return some b
  let some mro ← mroOf t | return none
  for c in mro do
    if let some (.builtin b) ← PyPure.immView c then return some b
  return none

/-- Whether the lookup of each of `names` on the class of `v` finds nothing or the own entry of the
built-in type that `v` derives from (`builtinBase?`). When that type defines each of `names`, as
`list` and `tuple` define `__iter__` and `__len__`, its C code, which calls them through `v`'s
type, then runs no user code. -/
def keepsOwn [PyReads m V] (v : V) (names : List String) : m Bool := do
  let base ← builtinBase? v
  let t ← PyReads.classOf v
  for n in names do
    if let some f ← lookupType t n then
      let own := match base, ← PyPure.immView f with
        | some b, some (.descr t' n' _) => t' == b && n' == n
        | _, _ => false
      if !own then return false
  return true

/-- The number of `v`, an `int`, `bool` or `float` or an instance of a subclass of `int` or `float`. -/
def numOf? [PyReads m V] (v : V) : m (Option Arith.Num) := do
  match ← PyPure.immView v with
  | some (.int i) => pure (some (.int i))
  | some (.bool x) => pure (some (.bool x))
  | some (.float f) => pure (some (.float f))
  | some _ => pure none
  | none => PyReads.numView v

/-- The number `v`, or the built-in part of `v` when it is an instance of a subclass of `int` or
`float`, as an immediate; `none` for any other value. -/
def numPart? [PyReads m V] (v : V) : m (Option V) := do
  match ← PyPure.immView v with
  | some (.int _) | some (.bool _) | some (.float _) => return some v
  | some _ => return none
  | none =>
    if ← PyPure.isUndef v then return none
    return (← PyReads.numView v).map fun
      | .int i => PyPure.imm (m := m) (.int i)
      | .float f => PyPure.imm (m := m) (.float f)
      | .bool b => PyPure.imm (m := m) (.bool b)

/-- Whether `v` is a dict (not an instance of a subclass of `dict`). -/
def isDict [PyReads m V] (v : V) : m Bool := return (← builtinClass? v) matches some .dict

/-- Whether `v` is a frozenset, if it is a set or a frozenset (not an instance of a subclass). -/
def anySet? [PyReads m V] (v : V) : m (Option Bool) := do
  match ← builtinClass? v with
  | some .«set» => pure (some false)
  | some .«frozenset» => pure (some true)
  | _ => pure none

/-- Whether `v` is a dict or an instance of a subclass of `dict`. -/
def isDictLike [PyReads m V] (v : V) : m Bool := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return false
  return (← builtinBase? v) == some .dict

/-- `some frozen` if `v` is a set (`false`) or a frozenset (`true`), or an instance of a subclass
of one. -/
def anySetLike? [PyReads m V] (v : V) : m (Option Bool) := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return none
  match ← builtinBase? v with
  | some .«set» => pure (some false)
  | some .«frozenset» => pure (some true)
  | _ => pure none

/-- What the set `s` holds. -/
def setMembers [PyReads m V] (s : V) : m (SetView V) := do
  let some vw ← PyReads.setView s | PyPure.modelInvariant "setMembers: operand assumption failed"
  pure vw

/-- A gap if walking the dict `src`'s entries while inserting them into the dict or set `dst`
could run user code: CPython walks `src`'s live entries (and a dict update raises `RuntimeError`
when they change), and the model walks them as they were. -/
def guardDictWalk [PyReads m V] (src dst : V) : m Unit := do
  let dk ← if ← isDictLike dst then PyReads.dictWalkKinds dst else PyReads.setWalkKinds dst
  if WalkKinds.mayRunUser [← PyReads.dictWalkKinds src, dk] then
    PyPure.gap "a walk of a dict whose comparisons may run user code is not modelled yet"

/-- Whether a walk of the sets `sets`, comparing members, may run user code. -/
def mayRunUserWalk [PyReads m V] (sets : List V) : m Bool :=
  return WalkKinds.mayRunUser (← sets.mapM PyReads.setWalkKinds)

/-- The bound of a walk's steps over a table that the walk's comparisons may grow: it only ends
the recursion. -/
def walkFuel : Nat := 2 ^ 32

/-- A walk of the live table of the set `s` from slot `i` on, as CPython's `set_next` makes it:
`f k h` on each member `k` with its stored hash `h`, the table read again at each step, since a
comparison that `f` makes may change it; the walk stops where `f` gives `false`, and gives whether
it went to the end. A table whose layout is inexact stops it with a gap (`setSlotAt`). -/
def setWalkLive [PyReads m V] (s : V) (f : V → Hash → m Bool) : Nat → Nat → m Bool
  | 0, _ => PyPure.gap "a walk of a set whose table keeps growing"
  | fuel + 1, i => do
    match ← PyReads.setSlotAt s i with
    | .past => return true
    | .hole => setWalkLive s f fuel (i + 1)
    | .entry k h => if ← f k h then setWalkLive s f fuel (i + 1) else return false

/-- Whether every member of the set `a` is in the set `b`, `eqv` comparing members: CPython's
`set_issubset`, walking `a`'s live table when a comparison may run user code. -/
def setIsSubset [PyReads m V] (eqv : V → V → m Bool) (a b : V) : m Bool := do
  if (← PyReads.setLen a) > (← PyReads.setLen b) then return false
  if ← mayRunUserWalk [a, b] then
    return ← setWalkLive a (fun k h => PyReads.setFind b k (some h) fun stored => eqv stored k)
      walkFuel 0
  let va ← setMembers a
  for (k, h) in va.unordered do
    if !(← PyReads.setFind b k (some h) fun stored => eqv stored k) then return false
  return true

/-- `a op b` for two sets or frozensets: `==` by size and `set_issubset`, and the subset order. -/
def setCompare [PyReads m V] (eqv : V → V → m Bool) (op : Arith.CmpOp) (a b : V) : m Bool := do
  let na ← PyReads.setLen a
  let nb ← PyReads.setLen b
  -- CPython answers `==` of two frozensets (or instances of subclasses of `frozenset`) with
  -- different cached hashes without a walk.
  if (op == .eq || op == .ne) && na == nb && (← anySetLike? a) == some true &&
      (← anySetLike? b) == some true && (← mayRunUserWalk [a, b]) then
    PyPure.gap "== of two frozensets whose members may run user code is not modelled yet"
  -- When the sizes decide, no member is compared: `(← …)` in `x && (← …)` would run first.
  match op with
  | .eq => if na == nb then setIsSubset eqv a b else return false
  | .ne => if na == nb then return !(← setIsSubset eqv a b) else return true
  | .le => setIsSubset eqv a b
  | .ge => setIsSubset eqv b a
  | .lt => if na < nb then setIsSubset eqv a b else return false
  | .gt => if na > nb then setIsSubset eqv b a else return false

/-- Whether `v` is an object of a built-in type whose operators are not modelled yet: not a list
or a dict, not a dict view, whose operators are its class's dunders (every operation that calls
`otherCheck` also calls a view's dunders), and not of a type that `hashesByAddr`. -/
def isOtherObject [PyReads m V] (v : V) : m Bool := do
  if (← PyPure.immView v).isSome || (← PyPure.isUndef v) then return false
  if ← dunderDispatched v then return false
  if (← listOf? v).isSome then return false
  match ← builtinClass? v with
  | some .dict | some .«set» | some .«frozenset» => return false
  | some b => return !hashesByAddr b
  | none => return true

/-- A gap if either operand is an object whose type's operators are not modelled yet. -/
def otherCheck [PyReads m V] (a b : V) : m Unit := do
  if (← isOtherObject a) || (← isOtherObject b) then
    PyPure.gap "the operators of this built-in type are not modelled yet"

/-- Whether `a op b` goes through the operands' dunders: a user object or a dict view on either
side. A dict view's partner whose operators the model doesn't have stops with a gap first. -/
def dunderOperands [PyReads m V] (a b : V) : m Bool := do
  let views := (← isTableDispatched a) || (← isTableDispatched b)
  if views then otherCheck a b
  return views || (← isUserObject a) || (← isUserObject b)

/-- CPython's `PyNumber_Index` on `v`: the `int` that it is (a `bool` as `0` or `1`, an instance
of a subclass of `int` as its number), or the `int` that its type's `__index__` gives; `none` if
its type has no `__index__`. -/
def indexValue? [PyCalls m V] (v : V) : m (Option Int) := do
  match ← PyPure.immViewAll v with
  | some (.int i) => return some i
  | some (.bool b) => return some (if b then 1 else 0)
  | some (.symHash _) => PyPure.gap "an index whose number depends on the hash seed"
  | some _ => return none
  | none =>
    if ← PyPure.isUndef v then return none
    if let some (.int i) ← PyReads.numView v then return some i
    if !(← isUserObject v) then return none
    let t ← PyReads.classOf v
    let some f ← lookupType t "__index__" | return none
    let g ← descrGetN dispatchDepth f (some v) t
    let r ← callN dispatchDepth g (PyPure.imm (m := m) (.tuple #[])) (← PyPure.allocDict)
    match ← PyPure.immView r with
    | some (.int i) => return some i
    | some (.bool _) => PyPure.gap indexWarnGap
    | _ =>
      if (← PyReads.numView r) matches some (.int _) then PyPure.gap indexWarnGap
      raiseBuiltin "TypeError" s!"__index__ returned non-int (type {← typeName r})"

/-- The repetition count of a sequence: `n` as `PyNumber_Index` converts it, a negative one
counted as `0`; `none` if `n` has no `__index__`.  A count that a C `Py_ssize_t` can't hold raises
`OverflowError`, as `PyNumber_AsSsize_t` does. -/
def repeatCount [PyCalls m V] (n : V) : m (Option Nat) := do
  let some i ← indexValue? n | return none
  if i < Arith.ssizeMin ∨ i > (Format.ssizeMax : Int) then
    raiseBuiltin "OverflowError" s!"cannot fit '{← typeName n}' into an index-sized integer"
  pure (some i.toNat)

/-- The `str`, `bytes` or `tuple` that `v` is, or that the built-in part of `v` is when `v` is an
instance of a subclass of one of them, as an immediate. -/
def seqImm? [PyReads m V] (v : V) : m (Option (Imm V)) := do
  match ← PyPure.immView v with
  | some (.str s) => return some (.str s)
  | some (.bytes b) => return some (.bytes b)
  | some (.tuple xs) => return some (.tuple xs)
  | some _ => return none
  | none =>
    if ← PyPure.isUndef v then return none
    if let some s ← PyReads.strView v then return some (.str s)
    if let some b ← PyReads.bytesView v then return some (.bytes b)
    if let some xs ← PyReads.tupleView v then return some (.tuple xs)
    return none

/-- The largest repetition that the model computes, in elements: beyond it, CPython may raise
`MemoryError`, which depends on the machine. -/
def maxRepeat : Nat := 2 ^ 28

/-- `xs * n`, as CPython repeats a sequence: empty for an empty `xs` or `n = 0`. -/
def repeatArray {α : Type} (xs : Array α) (n : Nat) : Array α :=
  if xs.isEmpty then #[] else (List.replicate n xs).foldl (· ++ ·) #[]

/-- `s * n` and `n * s` for a `str`, a `bytes`, a `tuple` or a list `s` and a count `n`; `none`
if the operands are not such a pair.  A `str` or `bytes` result longer than `Py_ssize_t` allows
raises `OverflowError`, as `unicode_repeat` and `bytes_repeat` check before they allocate; a
`tuple` or list result that long makes CPython raise `MemoryError`, where the model stops with a
gap. -/
def repeatSeq [PyCalls m V] (s n : V) : m (Option V) := do
  -- The count is converted only for a sequence: `2**100 * None` raises `TypeError`.
  let isSeq := (← listOf? s).isSome || (← seqImm? s).isSome
  if !isSeq then return none
  let some k ← repeatCount n | return none
  if let some xs ← listOf? s then
    if xs.size * k > maxRepeat then PyPure.gap "a repetition too large to model"
    return some (← PyPure.allocList (repeatArray xs k))
  match ← seqImm? s with
  | some (.str t) =>
    if t.s.isEmpty || k == 0 then return some (PyPure.imm (m := m) (.str (.ofString "")))
    if t.s.length * k > Format.ssizeMax then
      raiseBuiltin "OverflowError" "repeated string is too long"
    if t.s.length * k > maxRepeat then PyPure.gap "a repetition too large to model"
    return some (PyPure.imm (m := m) (.str (.ofString (String.join (List.replicate k t.s)))))
  | some (.bytes b) =>
    if b.size * k > Format.ssizeMax then raiseBuiltin "OverflowError" "repeated bytes are too long"
    if b.size * k > maxRepeat then PyPure.gap "a repetition too large to model"
    return some (PyPure.imm (m := m) (.bytes (repeatArray b k)))
  | some (.tuple xs) =>
    if xs.size * k > maxRepeat then PyPure.gap "a repetition too large to model"
    return some (PyPure.imm (m := m) (.tuple (repeatArray xs k)))
  | _ => return none

/-- `a + b` for two `str`s, two `bytes`, two `tuple`s or two lists, or instances of subclasses of
them; `none` otherwise. -/
def concatSeq [PyReads m V] (a b : V) : m (Option V) := do
  if let some xs ← listOf? a then
    if let some ys ← listOf? b then return some (← PyPure.allocList (xs ++ ys))
  match ← seqImm? a, ← seqImm? b with
  | some (.str x), some (.str y) => return some (PyPure.imm (m := m) (.str (x.append y)))
  | some (.bytes x), some (.bytes y) => return some (PyPure.imm (m := m) (.bytes (x ++ y)))
  | some (.tuple x), some (.tuple y) => return some (PyPure.imm (m := m) (.tuple (x ++ y)))
  | _, _ => return none

/-- A gap before `bytes`'s concatenation of `a` and `b` (CPython's `bytes_concat`), which reads each
operand through the buffer protocol: for an instance of a subclass of `bytes` whose class's first
`__buffer__` along its MRO isn't `bytes`'s, or whose MRO defines `__release_buffer__`, since CPython
calls them. -/
def bytesBufferGap [PyReads m V] (a b : V) : m Unit := do
  for v in [a, b] do
    if (← PyPure.immView v).isNone && (← seqImm? v) matches some (.bytes _) then
      let own ← match ← ownerAlongMro? v "__buffer__" with
        | some c => pure ((← PyPure.immView c) matches some (.builtin .bytes))
        | none => pure false
      if !own || (← ownerAlongMro? v "__release_buffer__").isSome then
        PyPure.gap "a bytes concatenation with an instance of a subclass of bytes whose class defines __buffer__ or __release_buffer__ is not modelled yet"

/-- The name of `v`'s type if it is a `str`, a `bytes`, a `tuple` or a list, or of the one of them
that `v`'s type derives from. -/
def seqName? [PyReads m V] (v : V) : m (Option String) := do
  match ← seqImm? v with
  | some (.str _) => pure (some "str")
  | some (.bytes _) => pure (some "bytes")
  | some (.tuple _) => pure (some "tuple")
  | some _ => pure none
  | none => return if (← listOf? v).isSome then some "list" else none

/-- A gap if either operand is an `int` whose number depends on the hash seed: the number fields
don't compute with it. -/
def symCheck [PyPure m V] (a b : V) : m Unit := do
  if (← PyPure.immViewAll a) matches some (.symHash _) || (← PyPure.immViewAll b) matches some (.symHash _) then
    PyPure.gap "arithmetic on a hash whose number the model does not know is not modelled yet"

/-- Whether `v` is a class: a built-in class, or an object whose class is a class. -/
def isClass [PyReads m V] (v : V) : m Bool := do
  match ← PyPure.immView v with
  | some (.builtin b) => pure (b.info.kind == .type)
  | some _ => pure false
  | none => return (← builtinClass? v) matches some .type

/-- Whether `v` is an instance of a class whose first built-in base is `object`: its operators are its
class's dunders and `object`'s, none of a built-in type's. -/
def isPlainUser [PyReads m V] (v : V) : m Bool := do
  if !(← isUserObject v) then return false
  let t ← PyReads.classOf v
  match ← classData? t with
  | some cd =>
    match ← PyPure.immView cd.solidBase with
    | some (.builtin b) => return b == .object
    -- A class with slots of its own, or a C type that a piece makes, is its own solid base: the
    -- first built-in type of its MRO decides.
    | _ =>
      let some mro ← mroOf t | return false
      for c in mro do
        if let some (.builtin b) ← PyPure.immView c then return b == .object
      return false
  | none => return false

/-- **`self.name(*args)`** for the special method `name` of `self`'s type, found on the type as
CPython's `lookup_maybe_method` finds it and bound to `self`; `none` if the type has none. -/
def callSpecial? [PyCalls m V] (self : V) (name : String) (args : Array V) : m (Option V) := do
  let t ← PyReads.classOf self
  match ← lookupType t name with
  | none => pure none
  | some f =>
    let g ← descrGetN dispatchDepth f (some self) t
    some <$> callSlotN dispatchDepth name f t g (PyPure.imm (m := m) (.tuple args)) (← PyPure.allocDict)

/-- Whether `v` is `NotImplemented`. -/
def isNotImpl [PyPure m V] (v : V) : m Bool :=
  return (← PyPure.immView v) matches some .notImplemented

/-- The forward and reflected dunders of a binary operator. -/
def binDunders : Arith.BinOp → String × String
  | .add => ("__add__", "__radd__") | .sub => ("__sub__", "__rsub__")
  | .mul => ("__mul__", "__rmul__") | .trueDiv => ("__truediv__", "__rtruediv__")
  | .floorDiv => ("__floordiv__", "__rfloordiv__") | .mod => ("__mod__", "__rmod__")
  | .pow => ("__pow__", "__rpow__") | .lshift => ("__lshift__", "__rlshift__")
  | .rshift => ("__rshift__", "__rrshift__") | .and => ("__and__", "__rand__")
  | .or => ("__or__", "__ror__") | .xor => ("__xor__", "__rxor__")

/-- The built-in sequence type and the name of the `+`, `*`, `+=` or `*=` that `f` is
(`list.__add__`, `str.__mul__`, `list.__iadd__`): CPython's `sq_concat`, `sq_repeat`,
`sq_inplace_concat` and `sq_inplace_repeat`, which the number protocol doesn't try; `none` for any
other `f`. -/
def seqSlot? [PyPure m V] (f : V) : m (Option (Builtin × String)) := do
  match ← PyPure.immView f with
  | some (.descr t n _) =>
    if [Builtin.list, .tuple, .str, .bytes].contains t &&
        ["__add__", "__mul__", "__rmul__", "__iadd__", "__imul__"].contains n then
      return some (t, n)
    return none
  | _ => return none

/-- Whether `f`, found as `name` on the type of `self`, is a sequence's slot (`seqSlot?`) and
`self` is a value of that built-in sequence type: then the sequence protocol handles it, not the
number protocol. On an object of another type, the slot is called as any dunder is: CPython's type
check raises, and the model stops with a gap where it binds the slot (`descrGetN`).

An instance of a subclass of that sequence counts as a value of it only when the slot is found
under its own name and no user class of its MRO defines a dunder of the slot's family: `__add__`,
`__radd__` or `__iadd__` for `+`, and `__mul__`, `__rmul__` or `__imul__` for `*`. Otherwise
CPython's number slot may call the slot, which the model doesn't follow, so it stops with a gap.
`__iadd__` and `__imul__` are separate in-place slots, so the gap on them is conservative. -/
def seqSlotApplies [PyReads m V] (f self : V) (name : String) : m Bool := do
  let some (t, n) ← seqSlot? f | return false
  if !(← isUserObject self) then return true
  let some mro ← mroOf (← PyReads.classOf self) | return false
  if !(← inMro (PyPure.imm (m := m) (.builtin t)) mro) then return false
  if n != name then
    PyPure.gap s!"a {t.info.name} slot found as {name} on an instance of a subclass of {t.info.name} is not modelled yet"
  let family := if n == "__add__" || n == "__iadd__" then ["__add__", "__radd__", "__iadd__"]
    else ["__mul__", "__rmul__", "__imul__"]
  for c in mro do
    if let some cd ← classData? c then
      for d in family do
        if (← dictFindStr cd.ns d).isSome then
          PyPure.gap s!"a {t.info.name} slot on an instance of a subclass of {t.info.name} with its own {d} is not modelled yet"
  return true

/-- Whether the type of `v` keeps the sequence slot that the dunders `names` fill (`__add__` for
`sq_concat`, `__mul__` and `__rmul__` for `sq_repeat`), if it has one; the caller checks that `v`
is a sequence. A built-in value's type keeps it. A user class keeps it only when each name's
lookup on its MRO finds, under that same name, the slot of a sequence type on its MRO: CPython's
`update_one_slot` clears the slot when a lookup finds anything else, since the slot has no generic
function. -/
def hasSeqSlot [PyReads m V] (v : V) (names : List String) : m Bool := do
  if !(← isUserObject v) then return true
  let t ← PyReads.classOf v
  let some mro ← mroOf t | PyPure.gap "a class without an MRO"
  names.allM fun n => do
    let some f ← lookupType t n | return false
    let some (s, n') ← seqSlot? f | return false
    return n' == n && (← inMro (PyPure.imm (m := m) (.builtin s)) mro)

/-- The built-in types whose binary and comparison slots give `NotImplemented` for an operand that
is a plain user object: the exceptions, the iterators, and the types listed here. The sequences'
`+` and `*`, the `%` of `str` and `bytes`, and the in-place slots of `list` and `dict` take other
operands, but other rules handle them before (`seqSlotApplies`, `printfFirst?`, `inplaceOp`). -/
def givesNotImpl (b : Builtin) : Bool :=
  b.info.mro.contains .BaseException || b.info.name.endsWith "iterator" ||
  [Builtin.NoneType, .NotImplementedType, .ellipsis, .bool, .int, .float, .complex, .str, .bytes,
    .tuple, .range, .slice, .list, .dict, .set, .frozenset, .type, .object, .function,
    .builtin_function_or_method, .method, .«method-wrapper», .wrapper_descriptor,
    .method_descriptor, .classmethod_descriptor, .getset_descriptor, .member_descriptor, .module,
    .cell, .property, .classmethod, .staticmethod, .super, .zip, .enumerate, .reversed, .filter,
    .map, .dict_values, .traceback, .«_sitebuiltins.Quitter», .«_sitebuiltins._Helper»,
    .«_sitebuiltins._Printer»].contains b

/-- One side of CPython's `binary_op1` and `do_richcompare`: the dunder `name` of `self`'s type,
a user function or a built-in type's slot, called with `other`; `none` when the type has no such
dunder (a sequence's own `+` and `*` on a value of that sequence, which CPython tries after the
numbers, count as none: `seqSlotApplies`) or it gave `NotImplemented`.  With `swallow`, as
`slot_tp_richcompare` does, an exception raised while the
dunder is bound to `self` counts as none too. -/
def trySlot [PyCalls m V] (self other : V) (name : String) (swallow : Bool := false) :
    m (Option V) := do
  -- A built-in value's own slot can take only another built-in value or an instance of a
  -- subclass of a built-in type: against a plain user object it gives `NotImplemented`, for the
  -- types of `givesNotImpl`. Another type's own slot may not (a `mappingproxy`'s forward to its
  -- dict, a `ModuleSpec`'s `__eq__` reads the other operand's attributes), so it stops with a gap.
  -- A dict view's slot is its class's table entry, called.
  if !(← dunderDispatched self) && ((← isPlainUser other) || !(← isUserObject other)) then
    if let some (.builtin b) ← PyPure.immView (← PyReads.classOf self) then
      if !givesNotImpl b then
        let cls := PyPure.imm (m := m) (.builtin b)
        let ownSlot (n : String) : m Bool := do
          let some f ← lookupType cls n | return false
          return !((← PyPure.immView f) matches some (.descr .object _ _))
        -- `object.__ne__` calls the type's own `__eq__`.
        if (← ownSlot name) || (name == "__ne__" && (← ownSlot "__eq__")) then
          PyPure.gap s!"the {name} of a {b.info.name} with a user object is not modelled yet"
    return none
  let t ← PyReads.classOf self
  let some f ← lookupType t name | return none
  if ← seqSlotApplies f self name then return none
  let g? ← if swallow then bindMaybe f self t
    else some <$> descrGetN dispatchDepth f (some self) t
  let some g := g? | return none
  let r ← callSlotN dispatchDepth name f t g (PyPure.imm (m := m) (.tuple #[other])) (← PyPure.allocDict)
  if ← isNotImpl r then pure none else pure (some r)

/-- What CPython's number slot that a pair of dunders fills (`nb_add` for `__add__` and
`__radd__`) holds for a class: `generic`, the slot function that calls the class's dunders
(`slot_nb_add`); `builtin b`, the C function of the built-in type `b`; `empty`; or
`genericOrEmpty`, one of the two, which CPython chose from the class's history. -/
inductive NumSlot where
  | generic
  | builtin (b : Builtin)
  | empty
  | genericOrEmpty

/-- Whether the built-in type `b` is a sequence whose `__add__`, `__mul__` and `__rmul__` wrap its
sequence slots (`sq_concat`, `sq_repeat`), not a number slot: its own table has `__add__` and no
`__radd__`, which `add_operators` gives a number slot together. -/
def isSeqType (b : Builtin) : Bool :=
  b.ownNames.any (·.1 == "__add__") && !b.ownNames.any (·.1 == "__radd__")

/-- Whether `f` is a slot wrapper of a built-in sequence's `+` or `*` (`isSeqType`): `list.__add__`,
`tuple.__mul__`, `str.__rmul__`. -/
def isSeqWrapper [PyPure m V] (f : V) : m Bool := do
  match ← PyPure.immView f with
  | some (.descr b n .slotWrapper) =>
    return isSeqType b && ["__add__", "__mul__", "__rmul__"].contains n
  | _ => return false

/-- **CPython's number slot of the class `t`** that the dunders `fwd` and `rev` fill, as
`update_one_slot` sets it from what `t`'s lookups of the two names find:

* an entry that is not a slot wrapper of that same name (a function, any other object) makes it
  `generic`;
* a number slot's wrapper under its own name gives `builtin b` when its type `b` is on `t`'s MRO
  and the other name finds neither a wrapper of another type nor a sequence's wrapper
  (`isSeqWrapper`); otherwise `generic`;
* on a class with a built-in sequence on its MRO, a wrapper of `__add__`, `__mul__` or `__rmul__`
  makes the slot generic only if it was set before (`resolve_slotdups`), so when no other entry
  decides, the slot is `empty` when no user class on the MRO holds either name or lost one by a
  deletion (`numSlotEmptySince`), and `genericOrEmpty` otherwise;
* without an entry for either name, the slot is `empty`. -/
def numSlotOf [PyReads m V] (t : V) (fwd rev : String) : m NumSlot := do
  let some mro ← mroOf t | PyPure.gap "a class without an MRO"
  let mut seqOnMro := false
  for c in mro do
    if let some (.builtin b) ← PyPure.immView c then
      if isSeqType b then seqOnMro := true
  let mut generic := false
  let mut useGeneric := false
  let mut history := false
  let mut specific : Option Builtin := none
  for n in [fwd, rev] do
    let some f ← lookupType t n | continue
    match ← PyPure.immView f with
    | some (.descr b n' .slotWrapper) =>
      if n' != n then
        generic := true
        useGeneric := true
      else
        -- `resolve_slotdups`: `__add__`, `__mul__` and `__rmul__` also fill a sequence slot, which
        -- a class has only from a built-in sequence on its MRO.
        if ["__add__", "__mul__", "__rmul__"].contains n && seqOnMro then history := true
        else generic := true
        if !(← isSeqWrapper f) && (specific.isNone || specific == some b) &&
            (← inMro (PyPure.imm (m := m) (.builtin b)) mro) then
          specific := some b
        else useGeneric := true
    | _ =>
      generic := true
      useGeneric := true
  if let some b := specific then
    if !useGeneric then return .builtin b
  if generic then return .generic
  if !history then return .empty
  if ← numSlotEmptySince mro fwd rev then return .empty
  return .genericOrEmpty
where
  /-- Whether every class of `mro` kept its number slot for `fwd` and `rev` empty since it was
  made: a class with a namespace that has neither name, and from which neither was deleted
  (`ClassData.numDundersDeleted`); or a built-in type whose lookups of the two names find nothing
  or a sequence's wrapper. -/
  numSlotEmptySince (mro : Array V) (fwd rev : String) : m Bool := do
    for c in mro do
      match ← classData? c with
      | some cd =>
        if cd.numDundersDeleted.contains fwd || cd.numDundersDeleted.contains rev then return false
        if (← dictFindStr cd.ns fwd).isSome || (← dictFindStr cd.ns rev).isSome then return false
      | none =>
        for n in [fwd, rev] do
          if let some f ← lookupType c n then
            if !(← isSeqWrapper f) then return false
    return true

/-- **Whether `a op b` tries `b`'s reflected dunder `rev` first**, as `binary_op1` decides it from
the number slots of `a`'s type `ta` and `b`'s type `tb` for the dunders `fwd` and `rev`
(`numSlotOf`), when `tb` is a proper subclass of `ta`: when both slots are generic, CPython's
`method_is_overloaded` (`methodOverloadedHook`); when `ta`'s slot is generic and `tb`'s is a
built-in's, always; when `ta`'s slot is a built-in's or empty, when `tb`'s `rev` is another entry
than `ta`'s, or a gap when `tb` has `rev` and its slot may be generic or empty. When a slot is
`genericOrEmpty`, the answer is the one that both of its states give, where the reads of
`method_is_overloaded` run no user code (`quietMeta`, `noGetattr`), and a gap otherwise. -/
def overridesReflected [PyCalls m V] (ta tb : V) (fwd rev : String) : m Bool := do
  if (← PyPure.identical ta tb) == .yes then return false
  let some mro ← mroOf tb | return false
  if !(← inMro ta mro) then return false
  let sa ← numSlotOf ta fwd rev
  if sa matches .builtin _ | .empty then
    let x ← lookupType tb rev
    -- `tb`'s slot runs first, and calls `x`, only when it is set, which its history may decide.
    if x.isSome && (← numSlotOf tb fwd rev) matches .genericOrEmpty then
      return ← historyGap tb
    -- `binary_op1` calls `tb`'s slot first when it differs from `ta`'s C slot or empty one.
    match x, ← lookupType ta rev with
    | some x, some y => return (← PyPure.identical x y) != .yes
    | some _, none => return true
    | _, _ => return false
  match sa, ← numSlotOf tb fwd rev with
  | .generic, .generic =>
    let hook := PyPure.imm (m := m) (.bound tb .type methodOverloadedHook .method)
    let r ← PyCalls.callBuiltin hook (PyPure.imm (m := m) (.tuple #[ta, strKey (m := m) rev]))
      (← PyPure.allocDict)
    match ← PyPure.immView r with
    | some (.bool x) => return x
    | _ => PyPure.modelInvariant "method_is_overloaded gives a bool"
  -- `binary_op1` calls `tb`'s C slot first, since it differs from `ta`'s generic one.
  | .generic, .builtin _ => return true
  -- `ta`'s slot is generic through an entry that `tb`'s lookups find too.
  | .generic, .empty => PyPure.modelInvariant "a subclass of a class whose number slot is generic has one"
  -- An empty slot of `tb` is never called first.
  | _, .empty => return false
  | sa, sb =>
    if !(sb matches .builtin _) && (← quietMeta ta) && (← quietMeta tb) then
      match ← lookupType tb rev, ← lookupType ta rev with
      -- `tb` has no `rev` to call first, and `method_is_overloaded` finds none.
      | none, _ => if ← noGetattr tb then return false
      -- `binary_op1` calls `tb`'s generic slot first when `ta`'s is empty, and
      -- `method_is_overloaded` finds `rev` on `tb` and, on `ta`, none or a slot wrapper, which the
      -- value read on `tb` differs from by identity.
      | some x, y =>
        let yQuiet ← match y with
          | none => noGetattr ta
          | some y => isSlotWrapper y
        if sa matches .genericOrEmpty && sb matches .generic && yQuiet && (← quietEntry x) then
          return true
    historyGap (if sa matches .genericOrEmpty then ta else tb)
where
  /-- The gap for a number slot of the class `t` that depends on `t`'s history. -/
  historyGap (t : V) : m Bool := do
    let some cd ← classData? t | PyPure.modelInvariant "a built-in type's number slot follows its table"
    PyPure.gap s!"a number slot of the class {cd.name} that CPython sets from the class's history is not modelled yet"
  /-- Whether the metaclass of `c` reads the attribute `rev` of `c` with `type`'s
  `__getattribute__`, and has no attribute `rev` of its own, so that the read runs no user code
  up to the lookup on `c`'s MRO. An entry found there may still run user code when it is read
  (`quietEntry`), and a lookup that finds none calls the metaclass's `__getattr__` (`noGetattr`). -/
  quietMeta (c : V) : m Bool := do
    let mt ← PyReads.classOf c
    let some ga ← lookupType mt "__getattribute__" | return false
    return (← PyPure.immView ga) matches some (.descr .type "__getattribute__" _) &&
      (← lookupType mt rev).isNone
  /-- Whether the metaclass of `c` has no `__getattr__`, which a read of `rev` on `c` that finds no
  entry would call. -/
  noGetattr (c : V) : m Bool := do
    return (← lookupType (← PyReads.classOf c) "__getattr__").isNone
  /-- Whether `y` is a slot wrapper, which reads as itself. -/
  isSlotWrapper (y : V) : m Bool := do
    return (← PyPure.immView y) matches some (.descr _ _ .slotWrapper)
  /-- Whether reading the class attribute `x` runs no user code and gives a value that a slot
  wrapper differs from by identity: a Python or built-in function, which reads as itself; a
  `property`, which reads as itself; or a `staticmethod` or `classmethod` of a Python or built-in
  function, which reads as that function or as a method bound to the class. -/
  quietEntry (x : V) : m Bool := do
    let isFunction (f : V) : m Bool := do
      return (← PyPure.immView (← PyReads.classOf f)) matches
        some (.builtin .function) | some (.builtin .builtin_function_or_method)
    match ← PyPure.immView (← PyReads.classOf x) with
    | some (.builtin .function) | some (.builtin .builtin_function_or_method)
    | some (.builtin .property) => return true
    | some (.builtin .«staticmethod») | some (.builtin .«classmethod») =>
      match ← PyReads.objView x with
      | some (.staticmethod (some f)) | some (.classmethod (some f)) => isFunction f
      | _ => return false
    | _ => return false

/-- CPython's `binary_op1` when an operand is a user object or a dict view: the forward dunder of
`a`'s type and the reflected one of `b`'s, the reflected first when CPython's slots try it first
(`overridesReflected`); `none` when both give `NotImplemented`. CPython reads both number slots
before it calls either, so before each call the operands' classes and the entries that their
lookups of `fwd` and `rev` find must still be the ones found first, or immediates of equal value;
otherwise the run stops with a gap. -/
def binaryDunder [PyCalls m V] (fwd rev : String) (a b : V) : m (Option V) := do
  let ta ← PyReads.classOf a
  let tb ← PyReads.classOf b
  let fa ← lookupType ta fwd
  let fb ← lookupType tb rev
  -- Two immediates of equal value count as the same entry: they act the same, and the model gives
  -- them no identity. The other values that `identical` can't tell apart are hashes whose number
  -- the model doesn't know, on which `immView` stops with a gap.
  let same (x y : Option V) : m Bool := do
    match x, y with
    | none, none => pure true
    | some x, some y => match ← PyPure.identical x y with
      | .yes => pure true
      | .no => pure false
      | .unknown => do
        discard <| PyPure.immView x
        discard <| PyPure.immView y
        pure true
    | _, _ => pure false
  let unchanged : m Unit := do
    let ta' ← PyReads.classOf a
    let tb' ← PyReads.classOf b
    if (← PyPure.identical ta ta') != .yes || (← PyPure.identical tb tb') != .yes ||
        !(← same fa (← lookupType ta' fwd)) || !(← same fb (← lookupType tb' rev)) then
      PyPure.gap "an operator whose operand's class or method changed during the operator is not modelled yet"
  let sameType := (← PyPure.identical ta tb) == .yes
  let revFirst ← if sameType || !(← isUserObject b) then pure false
    else overridesReflected ta tb fwd rev
  unchanged
  if revFirst then
    if let some r ← trySlot b a rev then return some r
    unchanged
    trySlot a b fwd
  else
    if let some r ← trySlot a b fwd then return some r
    if sameType then return none
    unchanged
    trySlot b a rev

/-- What `binary_op1` and CPython's operator functions do after the number slots: `+` and `*` of
sequences, with the messages of their `sq_concat` and `sq_repeat`; otherwise `TypeError`
("unsupported operand type(s) for +: 'int' and 'str'"), whose message names the operator by
`sym`. -/
def binaryTail [PyCalls m V] (sym : String) (op : Arith.BinOp) (a b : V) : m V := do
  otherCheck a b
  if op == .or && ((← isClass a) || (← isClass b)) then
    -- `type`'s `nb_or`, `type.__or__` of a class on the left, then `type.__ror__` of a class on
    -- the right, which make a union through a piece's body; `NotImplemented` from both raises
    -- the `TypeError` below.
    let slot (self other : V) (name : String) : m V := do
      PyCalls.callBuiltin (PyPure.imm (m := m) (.bound self .type name .slotWrapper))
        (PyPure.imm (m := m) (.tuple #[other])) (← PyPure.allocDict)
    if ← isClass a then
      let r ← slot a b "__or__"
      if !((← PyPure.immView r) matches some .notImplemented) then return r
    if ← isClass b then
      let r ← slot b a "__ror__"
      if !((← PyPure.immView r) matches some .notImplemented) then return r
  if op == .or && (← isDict a) && (← isDict b) then
    PyPure.modelInvariant "`|` of two dicts is `orOp`"
  if (op == .or || op == .and || op == .sub || op == .xor) &&
      (← anySet? a).isSome && (← anySet? b).isSome then
    PyPure.modelInvariant "an operator of two sets is `setOp`"
  match op with
  | .add =>
    let concat ← hasSeqSlot a ["__add__"]
    let name ← if concat then seqName? a else pure none
    if name == some "bytes" then bytesBufferGap a b
    if concat then
      if let some v ← concatSeq a b then return v
    match name with
    | some "bytes" =>
      -- A `bytes` concatenates any object with the buffer protocol, which a class gets from
      -- `__buffer__` in 3.12.
      if (← lookupType (← PyReads.classOf b) "__buffer__").isSome then
        PyPure.gap "a bytes concatenation with an object that has __buffer__ is not modelled yet"
      raiseBuiltin "TypeError" s!"can't concat {← typeName b} to {← typeName a}"
    | some t => raiseBuiltin "TypeError" s!"can only concatenate {t} (not \"{← typeName b}\") to {t}"
    | none => pure ()
  | .mul =>
    if (← seqName? a).isSome && (← hasSeqSlot a ["__mul__", "__rmul__"]) then
      if let some v ← repeatSeq a b then return v
      raiseBuiltin "TypeError" s!"can't multiply sequence by non-int of type '{← typeName b}'"
    if (← seqName? b).isSome && (← hasSeqSlot b ["__mul__", "__rmul__"]) then
      if let some v ← repeatSeq b a then return v
      raiseBuiltin "TypeError" s!"can't multiply sequence by non-int of type '{← typeName a}'"
  | _ => pure ()
  let msg := s!"unsupported operand type(s) for {sym}: '{← typeName a}' and '{← typeName b}'"
  raiseBuiltin "TypeError" msg

/-- `a % b` when `a`'s `__mod__` is `str`'s or `bytes`'s own, in `binary_op1`'s order: the
`__rmod__` of `b` first when CPython's slots try it first (`overridesReflected`); then `a`'s slot,
which formats whatever `b` is (`unicode_mod`, `bytes_mod`).  `none` for any other `a % b`. -/
def printfFirst? [PyCalls m V] (op : Arith.BinOp) (a b : V) : m (Option V) := do
  if op != .mod then return none
  let ta ← PyReads.classOf a
  let some f ← lookupType ta "__mod__" | return none
  let some (.descr t "__mod__" _) ← PyPure.immView f | return none
  if t != .str && t != .bytes then return none
  if ← isUserObject b then
    if ← overridesReflected ta (← PyReads.classOf b) "__mod__" "__rmod__" then
      if let some r ← trySlot b a "__rmod__" then return some r
  return some (← callFound "__mod__" f a ta #[b] (← PyPure.allocDict))

/-- `a op b`, CPython's `binary_op1`: the numbers, a user object's or a dict view's dunders in the
order of CPython's slots, then `+` and `*` of sequences, with the messages of their `sq_concat`
and `sq_repeat`; otherwise `TypeError` ("unsupported operand type(s) for +: 'int' and 'str'"),
whose message names the operator by `sym`. -/
def binaryOpAs [PyCalls m V] (sym : String) (op : Arith.BinOp) (a b : V) : m V := do
  if let some v ← PyReads.numBinary op a b then return v
  symCheck a b
  if let some r ← printfFirst? op a b then return r
  if ← dunderOperands a b then
    let (fwd, rev) := binDunders op
    if let some r ← binaryDunder fwd rev a b then return r
  binaryTail sym op a b

/-- `a op b`, as `binaryOpAs`. -/
def binaryOp [PyCalls m V] (op : Arith.BinOp) (a b : V) : m V := binaryOpAs (binSymbol op) op a b

/-- `a @ b`, with `sym` naming the operator: a user object's or a dict view's `__matmul__` and
`__rmatmul__`; no built-in type has it. -/
def matMultOpAs [PyCalls m V] (sym : String) (a b : V) : m V := do
  if (← dunderDispatched a) || (← dunderDispatched b) then
    if let some r ← binaryDunder "__matmul__" "__rmatmul__" a b then return r
  otherCheck a b
  raiseBuiltin "TypeError" s!"unsupported operand type(s) for {sym}: '{← typeName a}' and '{← typeName b}'"

/-- `a @ b`. -/
def matMultOp [PyCalls m V] (a b : V) : m V := matMultOpAs "@" a b

/-- `op a`: the numbers, and a user object's or a dict view's dunder; otherwise `TypeError` ("bad
operand type for unary -: 'str'"). -/
def unaryOp [PyCalls m V] (op : Arith.UnaryOp) (a : V) : m V := do
  if let some v ← PyReads.numUnary op a then return v
  symCheck a a
  if ← dunderDispatched a then
    let name := match op with
      | .neg => "__neg__" | .pos => "__pos__" | .invert => "__invert__" | .abs => "__abs__"
    if let some r ← callSpecial? a name #[] then return r
  otherCheck a a
  raiseBuiltin "TypeError" s!"bad operand type for {unarySymbol op}: '{← typeName a}'"

/-- `bool(v)`: `None` and the zeros and empty sequences are false; a user object's or a dict view's
`__bool__`, then its `__len__`, decide. -/
def truthy [PyCalls m V] (v : V) : m Bool := do
  match ← PyPure.immViewAll v with
  | some .none => pure false
  | some (.bool b) => pure b
  | some (.int i) => pure (i != 0)
  | some (.float f) => pure !(Arith.isZero f)
  | some (.str s) => pure !s.s.isEmpty
  | some (.bytes b) => pure !b.isEmpty
  | some (.tuple xs) => pure !xs.isEmpty
  | some (.range a b c) => pure (rangeLen a b c != 0)
  | some (.symHash _) => PyPure.gap "the truth of a hash whose number the model does not know"
  | some .notImplemented =>
    -- CPython warns, and the warning records itself in the module's `__warningregistry__`.
    PyPure.gap "the truth of NotImplemented, which warns, is not modelled yet"
  | some _ => pure true
  | none =>
    if ← PyPure.isUndef v then PyPure.gap "the truth of an undefined value"
    if ← dunderDispatched v then
      -- `__bool__`, which must give a `bool`, else `__len__`, else true.
      if let some r ← callSpecial? v "__bool__" #[] then
        match ← PyPure.immView r with
        | some (.bool b) => return b
        | _ => raiseBuiltin "TypeError" s!"__bool__ should return bool, returned {← typeName r}"
      if let some r ← callSpecial? v "__len__" #[] then
        -- `slot_sq_length`: the result as `PyNumber_Index` converts it, then a `Py_ssize_t`.
        let some n ← indexValue? r |
          raiseBuiltin "TypeError" s!"'{← typeName r}' object cannot be interpreted as an integer"
        if n < 0 then raiseBuiltin "ValueError" "__len__() should return >= 0"
        if n > (Format.ssizeMax : Int) then
          raiseBuiltin "OverflowError" "cannot fit 'int' into an index-sized integer"
        return n != 0
      return true
    if let some xs ← listOf? v then return !xs.isEmpty
    if ← isDict v then return (← PyReads.dictLen v) != 0
    if (← anySet? v).isSome then return (← PyReads.setLen v) != 0
    otherCheck v v
    pure true

/-- `not v`. -/
def notOp [PyCalls m V] (v : V) : m Bool := (! ·) <$> truthy v

/-- `x is y or x == y`, as CPython compares the members of a container, with `eq` for `==`.  Where
`is` is unknown and `==` is false, the two may be one NaN in CPython, which is equal to itself
there: a gap. -/
def sameOrEq [PyPure m V] (eq : V → V → m Bool) (x y : V) : m Bool := do
  -- For two tuples, `is` is never `yes`, and `==` is false only if their sizes differ or a pair
  -- of members gets false here.  A pair gets false only if it differs
  -- (`Value.identical_self_ne_no`, and this same argument for two tuples), so the two tuples
  -- differ, their `is` is `no`, and the gap below can't fire.  So `is` is skipped: it walks the
  -- tuples, and nested `==` would repeat the walk at each level.
  -- This check reads `immViewAll`, which doesn't stop on a hash whose number the model doesn't
  -- know, so such a member goes on to `is` and `==`. A model module's attribute is no tuple, and
  -- its view would stop with its gap before `is`, which knows it is itself.
  if (PyPure.modelCallee (m := m) x).isNone && (PyPure.modelCallee (m := m) y).isNone then
    if (← PyPure.immViewAll x) matches some (.tuple _) then
      if (← PyPure.immViewAll y) matches some (.tuple _) then return ← eq x y
  let same ← PyPure.identical x y
  if same matches .yes then return true
  if ← eq x y then return true
  if same matches .unknown then
    PyPure.gap "comparing values whose identity is unknown and that are not equal (a NaN)"
  return false

/-- A step that hands control back to the machine (a read of the world that changes nothing), so
that a walk over a long container whose comparisons run no request doesn't grow the native stack
with each member. -/
def pauseStep [PyReads m V] : m Unit := discard PyReads.depthC

/-- The first pair of members of `xs` and `ys` below `n`, from position `i` on, that are not
equal, `is` first and then `eq`; walked by position, with `fuel` above the positions left. -/
def firstDiff [PyPure m V] (eq : V → V → m Bool) (xs ys : Array V) (n : Nat) :
    Nat → Nat → m (Option (V × V))
  | 0, _ => PyPure.modelInvariant "firstDiff: the fuel ran out"
  | fuel + 1, i => do
    if i ≥ n then return none
    match xs[i]?, ys[i]? with
    | some x, some y =>
      if ← sameOrEq eq x y then firstDiff eq xs ys n fuel (i + 1) else pure (some (x, y))
    | _, _ => pure none

/-- The first position below both sizes at which the members of the lists `a` and `b` are not
equal (by `eqv`, after the identity shortcut), as `list_richcompare` walks them: both lists are
read again at each step, since a member's `__eq__` may change them; `none` when a list ends
first. -/
def listDiffLive [PyReads m V] (eqv : V → V → m Bool) (a b : V) : Nat → Nat → m (Option Nat)
  | 0, _ => PyPure.gap "a walk of a list that doesn't end"
  | fuel + 1, i => do
    let some xs ← listOf? a | PyPure.modelInvariant "a list compared that stopped being a list"
    let some ys ← listOf? b | PyPure.modelInvariant "a list compared that stopped being a list"
    match xs[i]?, ys[i]? with
    | some x, some y =>
      if ← sameOrEq eqv x y then listDiffLive eqv a b fuel (i + 1) else return some i
    | _, _ => return none

/-- `a op b` for two lists, as CPython's `list_richcompare`: different sizes are unequal; else the
first position whose members differ decides (`listDiffLive`), `==` and `!=` at once, and an
ordering by `last` on the two members, read again; with no such position, or when the comparison
that found it shrank a list past it, the sizes decide. -/
def listCompareLive [PyReads m V] {α : Type} (eqv : V → V → m Bool) (last : V → V → m α)
    (ofBool : Bool → α) (op : Arith.CmpOp) (a b : V) : m α := do
  let size (v : V) : m Nat := do
    let some xs ← listOf? v | PyPure.modelInvariant "a list compared that stopped being a list"
    pure xs.size
  if (← size a) != (← size b) && (op == .eq || op == .ne) then return ofBool (op == .ne)
  let some i ← listDiffLive eqv a b walkFuel 0 |
    return ofBool (holdsOrd op (compare (← size a) (← size b)))
  -- The comparison that stopped the walk may have shrunk a list: then the sizes decide.
  let sa ← size a
  let sb ← size b
  if i ≥ sa || i ≥ sb then return ofBool (holdsOrd op (compare sa sb))
  match op with
  | .eq => return ofBool false
  | .ne => return ofBool true
  | _ =>
    let some x := (← listOf? a).bind (·[i]?) | PyPure.modelInvariant "a list item"
    let some y := (← listOf? b).bind (·[i]?) | PyPure.modelInvariant "a list item"
    last x y

/-- CPython's default comparison, when no dunder gives a result: identity for `==` and `!=`,
`TypeError` for an ordering. -/
def richDefault [PyReads m V] (op : Arith.CmpOp) (a b : V) : m Bool := do
  match op with
  | .eq | .ne =>
    let same ← match ← PyPure.identical a b with
      | .yes => pure true
      | .no => pure false
      | .unknown => PyPure.gap "== of two values whose identity is unknown"
    return if op == .eq then same else !same
  | _ =>
    raiseBuiltin "TypeError"
      s!"'{cmpSymbol op}' not supported between instances of '{← typeName a}' and '{← typeName b}'"

/-- Whether the members of `xs` and `ys` at `i` are equal, `is` first and then `eq`; `true` past
the end of either. -/
def pairEq [PyPure m V] (eq : V → V → m Bool) (xs ys : Array V) (i : Nat) : m Bool :=
  match xs[i]?, ys[i]? with
  | some x, some y => sameOrEq eq x y
  | _, _ => pure true

/-- `true` when the record knows without a request that the members of `xs` and `ys` at `i` are the
same value, so that `pairEq` gives `true` without calling `eq`. -/
def pairSameFast (m : Type → Type 1) [PyPure m V] (xs ys : Array V) (i : Nat) : Option Bool :=
  match xs[i]?, ys[i]? with
  | some x, some y => if PyPure.identicalFast? (m := m) x y = some .yes then some true else none
  | _, _ => none

/-- The members of `xs` and `ys` at the position `i`, if both have one. -/
def pairAt [PyPure m V] (xs ys : Array V) : Option Nat → m (Option (V × V))
  | some i =>
    match xs[i]?, ys[i]? with
    | some x, some y => pure (some (x, y))
    | _, _ => pure none
  | none => pure none

/-- The first pair of members of `xs` and `ys` at one position that are not equal, `is` first and
then `eq`, searched by the record's `segFirstFalseIdxA`, which takes the pairs that are the same
value with a loop.  At the rule monad it is `firstDiff` from position 0 (`firstDiffIdx_eq`); at
another instance of the record, the two agree when its `bind` is associative, `pure` is a unit for
it, and `pairEq` gives `pure true` wherever `pairSameFast` answers, as `pairEq_of_fast` proves at
the rule monad. -/
def firstDiffIdx [PyPure m V] (eq : V → V → m Bool) (xs ys : Array V) : m (Option (V × V)) :=
  PyPure.segFirstFalseIdxA (pairSameFast m xs ys) (pairEq eq xs ys) (min xs.size ys.size) >>=
    pairAt xs ys

/-- `xs op ys` for two tuples or two lists, comparing their members with `cmp`: the first position
where the members are not equal decides, else the sizes do. -/
def seqCompare [PyPure m V] (cmp : Arith.CmpOp → V → V → m Bool) (op : Arith.CmpOp)
    (xs ys : Array V) : m Bool := do
  match ← firstDiffIdx (cmp .eq) xs ys with
  | none => return holdsOrd op (compare xs.size ys.size)
  | some (x, y) => match op with
    | .eq => return false
    | .ne => return true
    | _ => cmp op x y

/-- A gap, with the message `msg`, where a walk of the dict `d` by position, which started at the
keys version `version`, may have lost its place: `d`'s keys changed since, and either its entry
array may differ from CPython's (`dictLayout`), or it has a deleted entry and may have been resized.
CPython's resize compacts the entry array and moves the entries that the walk hasn't reached; the
model's table doesn't compact. While the array is CPython's (`DictTable.noteKey` marks a table
that CPython may have converted from `str` keys, which compacts it too), the smallest table holds 5
entries, holes included, before an insertion resizes it, so an array of at most 5 entries hasn't
been resized. -/
def compactGap [PyReads m V] (d : V) (version : Nat) (msg : String) : m Unit := do
  let (deleted, version') ← PyReads.dictFlags d
  if version' == version then return
  let (inexact, _) ← PyReads.dictLayout d
  if inexact || (deleted && (← PyReads.dictEntriesSize d) > 5) then PyPure.gap msg

/-- CPython's `dict_equal` from position `i` of `a`'s entry array on, for a walk that started at
`a`'s keys version `ver`: each live entry's key is looked up in `b` and the two values compared,
and the entry array is read again at each step, as CPython reads it, since a comparison may change
it (`compactGap`). -/
def dictEqualFrom [PyReads m V] (eqv : V → V → m Bool) (a b : V) (ver : Nat) : Nat → Nat → m Bool
  | 0, _ => PyPure.gap "a walk of a dict whose entry array keeps growing"
  | fuel + 1, i => do
    compactGap a ver "a dict whose entries may move during its comparison is not modelled yet"
    match ← PyReads.dictEntryAt a i with
    | .past => return true
    | .hole => dictEqualFrom eqv a b ver fuel (i + 1)
    | .entry k v h =>
      match ← PyReads.dictFind b k (some h) fun stored => eqv stored k with
      | none => return false
      | some w =>
        if !(← sameOrEq eqv v w) then return false
        dictEqualFrom eqv a b ver fuel (i + 1)

/-- `a == b` for two dicts, with `eqv` comparing keys and values: the same number of entries, and
each entry of `a`, in order, found in `b` by its stored hash with a value that is equal (`is`
first). -/
def dictEqual [PyReads m V] (eqv : V → V → m Bool) (a b : V) : m Bool := do
  if (← PyReads.dictLen a) != (← PyReads.dictLen b) then return false
  -- CPython walks an instance's `__dict__` in its class's order of shared keys.
  if (← PyReads.dictLayout a).2 && (← PyReads.dictLen a) > 1 then
    PyPure.gap "== of an instance's __dict__ with more than one attribute is not modelled yet"
  dictEqualFrom eqv a b (← PyReads.dictFlags a).2 walkFuel 0

/-- The dunder of a comparison. -/
def cmpDunder : Arith.CmpOp → String
  | .eq => "__eq__" | .ne => "__ne__" | .lt => "__lt__" | .le => "__le__" | .gt => "__gt__"
  | .ge => "__ge__"

/-- CPython's `do_richcompare` when an operand is a user object or a dict view: the reflected
comparison of `b`'s type first when it is a proper subclass of `a`'s, then `a`'s comparison,
then `b`'s reflected one; `none` when all give `NotImplemented`. -/
def richDunder [PyCalls m V] (op : Arith.CmpOp) (a b : V) : m (Option V) := do
  let ta ← PyReads.classOf a
  let tb ← PyReads.classOf b
  let sameType := (← PyPure.identical ta tb) == .yes
  let revFirst ← if sameType then pure false else
    match ← mroOf tb with
    | some mro => inMro ta mro
    | none => pure false
  let rev := cmpDunder (Arith.CmpOp.swap op)
  if revFirst then
    if let some r ← trySlot b a rev (swallow := true) then return some r
  if let some r ← trySlot a b (cmpDunder op) (swallow := true) then return some r
  if revFirst then return none
  trySlot b a rev (swallow := true)

/-- `a == b` for two methods of which one's function is a model module's value, such as a method
that a class of the run declares (`PyReads.classOrMethod`), as CPython's `method_richcompare` gives
it; `none` for any other values. When both functions are model values, it compares the instances,
then the functions, with no effect: methods on two instances are unequal. On one instance,
`is` on the functions stops with a gap for two different model values (`PyPure.identical`): a
class may bind one function under two names, or two functions, which the run's set doesn't say.
Against a method of another function, which CPython compares first by its `==`, which may run
code, it stops with a gap. -/
def modelMethodEq? [PyPure m V] (a b : V) : m (Option Bool) := do
  let some (.method f s) ← PyPure.immView a | return none
  let some (.method f' s') ← PyPure.immView b | return none
  match PyPure.modelCallee (m := m) f, PyPure.modelCallee (m := m) f' with
  | none, none => return none
  | some _, some _ => pure ()
  | _, _ => PyPure.gap "== of a method of a run's class and a method of another function, whose == \
      may run code, is not modelled"
  let same (x y : V) : m Bool := do
    match ← PyPure.identical x y with
    | .yes => pure true
    | .no => pure false
    | .unknown => PyPure.gap "== of two methods whose parts may be one object is not modelled yet"
  if !(← same s s') then return some false
  return some (← same f f')

/-- `a op b`, one C level deeper (CPython's `PyObject_RichCompare`), with
`fuel` the nested levels left before `Depth.c` reaches its limit: the
numbers; `str` and `bytes` by their code points and octets; tuples and lists member by member, the first
members that are not equal (by `==` with the identity shortcut) deciding; `==` and `!=` of two
Python methods by their functions (`==`) and their selves (`is`), as CPython's
`method_richcompare` does (`modelMethodEq?` for methods of a model module's function), and of two
method-wrappers or built-in methods by their type, name and kind and their selves (`is`), as
`wrapper_richcompare` and `meth_richcompare` do, except that the model counts two names of one C
function, such as `int.__floor__` and `int.__ceil__`, as different;
`==` and `!=` of other values by identity; otherwise `TypeError` ("'<' not supported between
instances of 'int' and 'str'"). -/
def richCompareN [PyCalls m V] : Nat → Arith.CmpOp → V → V → m Bool
  | 0, _, _, _ => PyPure.gap "a comparison nested deeper than the model follows"
  | fuel + 1, op, a, b => do
    -- Two numbers compare without nesting, so their level isn't counted.
    if let some r ← PyPure.numCompare op a b then return r
    PyReads.withDepth 1 do
      symCheck a b
      match ← PyPure.immView a, ← PyPure.immView b with
      | some (.str x), some (.str y) => return holdsOrd op (compare x.s y.s)
      | some (.bytes x), some (.bytes y) => return holdsOrd op (lexOrd compare x y)
      | some (.range a₁ b₁ c₁), some (.range a₂ b₂ c₂) =>
        match op with
        | .eq | .ne =>
          -- Two ranges are equal when they give the same sequence.
          let n₁ := rangeLen a₁ b₁ c₁
          let n₂ := rangeLen a₂ b₂ c₂
          let same := n₁ == n₂ && (n₁ == 0 || (a₁ == a₂ && (n₁ == 1 || c₁ == c₂)))
          return if op == .eq then same else !same
        | _ =>
          let msg := s!"'{cmpSymbol op}' not supported between instances of 'range' and 'range'"
          raiseBuiltin "TypeError" msg
      | some (.slice a₁ b₁ c₁), some (.slice a₂ b₂ c₂) =>
        -- A slice compares as the tuple of its three parts.
        richCompareN fuel op (PyPure.imm (m := m) (.tuple #[a₁, b₁, c₁]))
          (PyPure.imm (m := m) (.tuple #[a₂, b₂, c₂]))
      | some (.tuple xs), some (.tuple ys) =>
        seqCompare (fun o x y => do pauseStep; richCompareN fuel o x y) op xs ys
      | some (.method f₁ s₁), some (.method f₂ s₂) =>
        -- `method_richcompare`: the functions by `==` with the identity shortcut, which may run a
        -- user `__eq__`, then the selves by identity; methods of a model module's function as
        -- `modelMethodEq?` gives them.
        if op != .eq && op != .ne then
          let msg := s!"'{cmpSymbol op}' not supported between instances of '{← typeName a}' and '{← typeName b}'"
          raiseBuiltin "TypeError" msg
        let same ← match ← modelMethodEq? a b with
          | some r => pure r
          | none => if ← sameOrEq (richCompareN fuel .eq) f₁ f₂ then sameSelf s₁ s₂ else pure false
        return if op == .eq then same else !same
      | _, _ =>
        if ← dunderOperands a b then
          -- `PyObject_RichCompareBool`'s truth of a dunder's result; without one, `==` and `!=`
          -- compare identities.
          match ← richDunder op a b with
          | some r => return ← truthy r
          | none => return ← richDefault op a b
        if (← listOf? a).isSome && (← listOf? b).isSome then
          return ← listCompareLive (richCompareN fuel .eq) (richCompareN fuel op) id op a b
        if (op == .eq || op == .ne) && (← isDict a) && (← isDict b) then
          let same ← dictEqual (richCompareN fuel .eq) a b
          return if op == .eq then same else !same
        if (← anySet? a).isSome && (← anySet? b).isSome then
          return ← setCompare (richCompareN fuel .eq) op a b
        otherCheck a b
        match op with
        | .eq | .ne =>
          let same ← match ← PyPure.identical a b with
            | .yes => pure true
            | .no => pure false
            | .unknown =>
              -- Two method-wrappers or built-in methods of one descriptor or C function
              -- (`wrapper_richcompare`, `meth_richcompare`) are equal when their selves are one
              -- object.
              match ← PyPure.immView a, ← PyPure.immView b with
              | some (.bound s₁ t₁ n₁ k₁), some (.bound s₂ t₂ n₂ k₂) =>
                if t₁ == t₂ && n₁ == n₂ && k₁ == k₂ then sameSelf s₁ s₂
                else PyPure.gap "== of two equal values of this kind is not modelled yet"
              | _, _ => PyPure.gap "== of two equal values of this kind is not modelled yet"
          return if op == .eq then same else !same
        | _ =>
          let msg := s!"'{cmpSymbol op}' not supported between instances of '{← typeName a}' and '{← typeName b}'"
          raiseBuiltin "TypeError" msg
where
  /-- Whether the selves of two bound methods are one object, as CPython's comparisons of bound
  methods check; a gap where the model doesn't know. -/
  sameSelf (s₁ s₂ : V) : m Bool := do
    match ← PyPure.identical s₁ s₂ with
    | .yes => pure true
    | .no => pure false
    | .unknown => PyPure.gap "== of two bound methods whose selves may be one object is not modelled yet"

/-- `a op b`, as `richCompareN` from the top. -/
def richCompare [PyCalls m V] (op : Arith.CmpOp) (a b : V) : m Bool := do
  if let some r ← PyPure.numCompare op a b then return r
  -- The fuel only bounds the recursion: `Depth.c` reaches its limit first.
  richCompareN (cDepthLimit + 1 - (← PyReads.depthC)) op a b

/-- `a op b` as the operator gives it, with `fuel` the nested levels left: see `richCompareV`. -/
def richCompareVN [PyCalls m V] : Nat → Arith.CmpOp → V → V → m V
  | 0, _, _, _ => PyPure.gap "a comparison nested deeper than the model follows"
  | fuel + 1, op, a, b => do
    let boolV (r : Bool) : V := PyPure.imm (m := m) (.bool r)
    if let some r ← PyPure.numCompare op a b then return boolV r
    if ← dunderOperands a b then
      -- One C level, as `PyObject_RichCompare` counts it.
      return ← PyReads.withDepth 1 do
        match ← richDunder op a b with
        | some r => pure r
        | none => boolV <$> richDefault op a b
    if op != .eq && op != .ne then
      -- An ordering of two tuples or two lists gives the members' own result.
      let eqv (x y : V) : m Bool := do truthy (← richCompareVN fuel .eq x y)
      if let some (.tuple xs) ← PyPure.immView a then
        if let some (.tuple ys) ← PyPure.immView b then
          return ← PyReads.withDepth 1 do
            match ← firstDiffIdx (fun x y => do pauseStep; eqv x y) xs ys with
            | none => pure (boolV (holdsOrd op (compare xs.size ys.size)))
            | some (x, y) => richCompareVN fuel op x y
      if (← listOf? a).isSome && (← listOf? b).isSome then
        return ← PyReads.withDepth 1 (listCompareLive eqv (richCompareVN fuel op) boolV op a b)
    return boolV (← richCompare op a b)

/-- **`a op b`** as the operator gives it, CPython's `PyObject_RichCompare`: a user dunder's own
result, an ordering of tuples or lists the members' result, else the comparison of
`richCompare`. -/
def richCompareV [PyCalls m V] (op : Arith.CmpOp) (a b : V) : m V := do
  richCompareVN (cDepthLimit + 1 - (← PyReads.depthC)) op a b


/-- `not v`, as a `bool`. -/
def notValue [PyCalls m V] (v : V) : m V := (fun b => PyPure.imm (m := m) (.bool b)) <$> notOp v

end

end

end StrataPython.Dyn.Sem.Proto
