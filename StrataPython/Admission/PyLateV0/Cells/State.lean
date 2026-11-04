/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The cell layer: association-list environment and heap keyed by
(location, field), collection emptiness keyed by location, reads with the
unbound/bottom defaults, strong writes versus weak joins, state join/order,
and the recency fold that demotes a recent block to its summary. An absent
variable reads as {tunbound}, uniformly (the spec's stated default).
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import StrataPython.Admission.PyLateV0.Domains.Emptiness
public import StrataPython.Admission.PyLateV0.Cells.Selector

@[expose] public section

namespace StrataPython.Admission.PyLateV0

open Std

/-- The heap is a hash map, not an association list, because `join` is the most
    frequent operation in the interpreter and every cost in it was quadratic in
    the cell count: `heapKeys` built a set by folding a linear `Fset.insert`
    (O(H^2)), `join` did that twice, unioned the results (O(H^2) again), then per
    key did two linear `heapGet`s and, for a literal key, two more full scans.

    A corpus whose module level runs 280 `try`/`except` drivers -- each one a join
    -- against a heap that nothing prunes turned that into O(U^3): 57 minutes for
    one file. The same file with its drivers cut off took 7 seconds, which is why
    the defect stayed invisible until the corpus became admissible.

    `Repr` can no longer be derived, because a `HashMap` has none. It is written
    out below instead of dropped: downstream types derive `Repr` structurally, so
    removing it breaks them, and a state's debug rendering is worth keeping. -/
structure AState where
  env       : HashMap String AbsVal := {}
  heap      : HashMap (Loc × CellSelector) AbsVal := {}
  /-- Collection size, which subsumes emptiness: `Size.emptiness` projects it and
      `Size.emptiness_join` proves the projection is a lattice homomorphism, so
      every reader that wants only emptiness gets exactly what it got before. -/
  sizes     : HashMap Loc Size := {}
  /-- The call sites that lead to the frame this state belongs to. `allocate` puts the frame's
      objects on sites of their own (`NodeId.inFrames`). -/
  frames    : CallFrames
  /-- Whether the heap may hold an iterator's `.iteratorSource` cell. Without one,
      `markKeysChanged` has no iterator to mark and skips its scan of the heap. These two fields
      have no default, so that a builder that doesn't set them doesn't build. -/
  hasIterators : Bool
deriving Inhabited

/-- The state with no names, cells or sizes, outside any call. -/
def AState.empty : AState :=
  { frames := {}, hasIterators := false }

/-- Debug rendering only. Keys are sorted so the output is deterministic: a hash
    map's iteration order is not, and an unstable `Repr` makes a failing test
    print differently on each run. -/
instance : Repr AState where
  reprPrec st _ :=
    let cells := (st.heap.toList.map (fun (k, v) =>
      s!"({k.1.render}, {k.2.render}) -> {reprStr v}")).mergeSort (· < ·)
    let empt := (st.sizes.toList.map (fun (l, e) =>
      s!"{l.render} -> {reprStr e}")).mergeSort (· < ·)
    let vars := (st.env.toList.map (fun (x, v) =>
      s!"{x} -> {reprStr v}")).mergeSort (· < ·)
    Std.Format.text
      s!"AState env:={vars} heap:={cells} sizes:={empt}"

/-- Whether a write through this value may be a *strong* update of this location.

    All four conjuncts are load-bearing. One tag and one location mean the write
    cannot be landing somewhere else; `recent` means the location is the
    most-recent block of its site rather than the summary of every block, which is
    the only case where overwriting is sound; and no witness means no other name
    reaches the cell.

    This lived in four textually identical copies -- two called
    `completeStrongTarget`, two called `isSoleRecentTarget` -- and no test
    distinguished them. It belongs here, beside `heapSet` and `heapJoin`, because
    it is the rule for choosing between them, not a per-transfer judgement. -/
def strongUpdateTarget (value : AbsVal) (l : Loc) : Bool :=
  value.tags == [l.cls.tag] &&
    value.locs == [l] &&
    l.recent &&
    !value.witness

namespace AState

def envGet (st : AState) (x : String) : AbsVal :=
  st.env.getD x unboundV

def envSet (st : AState) (x : String) (v : AbsVal) : AState :=
  { st with env := st.env.insert x v.reduce }

def envKill (st : AState) (x : String) : AState :=
  st.envSet x unboundV

/-- The most recent block that `allocate st site cls` makes. -/
def recentAt (st : AState) (site : NodeId) (cls : LocCls) : Loc :=
  ⟨site.inFrames st.frames, cls, true⟩

def heapGet (st : AState) (l : Loc) (f : CellSelector) : AbsVal :=
  st.heap.getD (l, f) AbsVal.bot

/-- Whether a cell exists at all, which is not the same question as whether its
    value is non-bottom: a cell can exist holding bottom. Key presence is cell
    existence, the same distinction the join records. -/
def heapHas (st : AState) (l : Loc) (f : CellSelector) : Bool :=
  st.heap.contains (l, f)

/-- Mark every builtin iterator over the dict or set `l`, or over a view of it: its keys may
have changed, so the iterator's next step may raise RuntimeError. -/
def markKeysChanged (st : AState) (l : Loc) : AState := Id.run do
  if !st.hasIterators then return st
  let sources := st.heap.fold (init := [l]) fun acc key v =>
    if key.2 == .dictViewSource && v.locs.contains l then key.1 :: acc else acc
  let iterators := st.heap.fold (init := ([] : List Loc)) fun acc key v =>
    if key.2 == .iteratorSource && v.locs.any sources.contains then key.1 :: acc else acc
  iterators.foldl (fun st i => { st with heap := st.heap.insert (i, .keysChanged) (V [.tnone]) }) st

/-- Whether the dict or set that `iterator` walks may have changed its keys since `iterator` was
made (`markKeysChanged`). -/
def keysMayHaveChanged (st : AState) (iterator : AbsVal) : Bool :=
  iterator.locs.any fun l => !(st.heapGet l .keysChanged).isBot

/-- Whether `l` is a dict or a set, whose iterators raise when its keys change. -/
def keyedCollection (l : Loc) : Bool :=
  match l.cls with
  | .dict | .td _ | .set => true
  | _ => false

/-- Whether writing `v` into cell `f` of `l` may change `l`'s keys. Any write to the key or
element summary may add a key: the summary can't say whether the key was already there, e.g.
`d[k] = 0` with `k` from `for k in d`. A literal key changes when its presence does. -/
def changesKeys (st : AState) (l : Loc) (f : CellSelector) (v : AbsVal) : Bool :=
  keyedCollection l &&
    match f with
    | .dictKeys | .elem => true
    | .literalKey _ =>
      let old := st.heapGet l f
      let oldMayBeAbsent := !st.heapHas l f || Tag.tmissing ∈ old.tags
      let oldMayBePresent := st.heapHas l f && !(old.withoutTags [.tmissing]).isBot
      (!(v.withoutTags [.tmissing]).isBot && oldMayBeAbsent) ||
        (Tag.tmissing ∈ v.tags && oldMayBePresent)
    | _ => false

/-- Whether writing `v` into cell `f` puts an element into a collection: a value in its element
summary, a tuple slot or its key summary, or a literal key that may be present. -/
def addsElement (f : CellSelector) (v : AbsVal) : Bool :=
  match f with
  | .elem | .tupleSlot _ | .dictKeys => !v.isBot
  | .literalKey _ => !(v.withoutTags [.tmissing]).isBot
  | _ => false

/-- `st` with the emptiness of `l` unknown if `st` records `l` as empty: a collection that holds no
element can't stay empty when an element is written into it. A writer that knows more records it
after the write, as a display records that it isn't empty. -/
def unrecordEmpty (st : AState) (l : Loc) : AState :=
  match st.sizes.get? l with
  | some s => if s.emptiness == .empty then { st with sizes := st.sizes.insert l .top } else st
  | none => st

/-- The key and the value that writing `v` into cell `f` of the dict `l` may store, for the pairs
of `l.items()` (`joinIntoItemPairs`): bottom for a cell that holds neither, and for a literal key
that the write leaves absent. -/
def storedItem (l : Loc) (f : CellSelector) (v : AbsVal) : AbsVal × AbsVal :=
  match l.cls, f with
  | .dict, .dictKeys | .td _, .dictKeys => (v, AbsVal.bot)
  | .dict, .dictValues | .td _, .dictValues => (AbsVal.bot, v)
  | .dict, .literalKey key | .td _, .literalKey key =>
    let present := v.withoutTags [.tmissing]
    if present.isBot then (AbsVal.bot, AbsVal.bot) else (strLitV key, present)
  | _, _ => (AbsVal.bot, AbsVal.bot)

/-- `st` with `key` and `value` joined into each of `pairs`, the pairs of a dict's `items()` views
(`.itemPairs`). CPython makes a pair when an iteration of the view gives it, from what the dict
holds then, and the pair keeps those values. So a pair's slots hold everything that the dict held
since `items()` made the pair: what it held then, and each later write. The pairs' cells are
written directly, because a tuple's cells need none of `heapSet`'s updates. -/
def joinIntoItemPairs (st : AState) (pairs : List Loc) (key value : AbsVal) : AState :=
  if key.isBot && value.isBot then st else
  let joinCell := fun (heap : HashMap (Loc × CellSelector) AbsVal) (cell : Loc × CellSelector)
      (v : AbsVal) =>
    if v.isBot then heap else heap.insert cell ((heap.getD cell AbsVal.bot).join v).reduce.capLits
  let joinPair := fun (heap : HashMap (Loc × CellSelector) AbsVal) (pair : Loc) =>
    joinCell (joinCell (joinCell heap (pair, .tupleSlot 0) key) (pair, .tupleSlot 1) value)
      (pair, .elem) (key.join value)
  pairs.foldl (fun st pair => { st with heap := joinPair st.heap pair }) st

/-- `st` with what writing `v` into cell `f` of the dict `l` may store joined into the pairs of
`l.items()` (`joinIntoItemPairs`): a pair that an iteration gives later may hold it. -/
def joinWriteIntoItemPairs (st : AState) (l : Loc) (f : CellSelector) (v : AbsVal) : AState :=
  match st.heap[(l, CellSelector.itemPairs)]? with
  | some pairs =>
    let item := storedItem l f v
    st.joinIntoItemPairs pairs.locs item.1 item.2
  | none => st

def heapSet (st : AState) (l : Loc) (f : CellSelector) (v : AbsVal) : AState :=
  let st := if changesKeys st l f v then markKeysChanged st l else st
  let st := if addsElement f v then st.unrecordEmpty l else st
  let st := st.joinWriteIntoItemPairs l f v
  { st with heap := st.heap.insert (l, f) v.reduce.capLits,
            hasIterators := st.hasIterators || f == .iteratorSource }

/-- `st` after joining `v` into cell `f` of `l`. When the cell exists and `v` adds nothing to it
(`AbsVal.covers`), the cell stays, and only the keys change as the write would change them, and the
pairs of `l.items()` get what the write stores, which a pair made after the cell got it may lack. -/
def heapJoin (st : AState) (l : Loc) (f : CellSelector) (v : AbsVal) : AState :=
  let old := st.heapGet l f
  if st.heapHas l f && old.covers v then
    let st := if changesKeys st l f old then markKeysChanged st l else st
    let st := st.joinWriteIntoItemPairs l f v
    { st with hasIterators := st.hasIterators || f == .iteratorSource }
  else st.heapSet l f (old.join v)

/-- `st` after a store of `value` into the dict `l` through `index`, a key that isn't a single
literal. The store may hit the cell of each literal key that `index` may equal, so `value` joins
into that cell: after `d = {"a": 1}; d[k] = "x"`, `d["a"]` may be `"x"`. -/
def joinIntoLiteralKeys (st : AState) (l : Loc) (index value : AbsVal) : AState :=
  -- The key's literals, computed once for the whole fold.
  let anyKey := Tag.tany ∈ index.tags || (Tag.tstr ∈ index.tags && index.strOpen)
  let literals : HashSet String := if Tag.tstr ∈ index.tags then
      HashSet.ofList index.strLits else {}
  let mayEqual := fun (k : String) => anyKey || literals.contains k
  let hit := st.heap.fold (init := ([] : List String)) fun acc key _ =>
    match key with
    | (l', .literalKey k) => if l' == l && mayEqual k then k :: acc else acc
    | _ => acc
  hit.foldl (fun st k => st.heapJoin l (.literalKey k) value) st

/-- `st` after a write of `value` under the literal key `key` of the dict `l`: strong when
`strong`, weak otherwise. A weak write may not have happened to this dict, so a cell that held
nothing before also gets `.tmissing`: the value alone would read back as proof that the key is
present. -/
def storeLiteralKey (st : AState) (l : Loc) (key : String) (value : AbsVal) (strong : Bool) :
    AState :=
  let cell := CellSelector.literalKey key
  if strong then st.heapSet l cell value
  else
    let stored := if (st.heapGet l cell).isBot then value.join (V [.tmissing]) else value
    st.heapJoin l cell stored

/-- The heap write a store performs: strong when the target is unambiguous and
    most-recent, weak otherwise. Stating it once removes the chance of a transfer
    picking the wrong one, which is what four copies of the predicate invited. -/
def heapStore (st : AState) (value : AbsVal) (l : Loc) (f : CellSelector)
    (v : AbsVal) : AState :=
  if strongUpdateTarget value l then st.heapSet l f v else st.heapJoin l f v

/-- How many tuple slots a location carries.

    Written out three times -- `Machine`, `RuleContracts`, `RuleIteration` -- as a
    filter over the heap followed by `.length`, which the port to a hash map
    surfaced by breaking all three identically. -/
def tupleSlotCount (st : AState) (l : Loc) : Nat :=
  st.heap.fold (init := 0) fun count key _ =>
    if key.1 == l then
      match key.2 with
      | .tupleSlot _ => count + 1
      | _ => count
    else count

/-- `tupleSlotCount st l` for each `l` of `ls`, in one pass over the heap, where `tupleSlotCount`
passes over the whole heap for each. A location without slots has no entry. -/
def tupleSlotCounts (st : AState) (ls : List Loc) : HashMap Loc Nat :=
  if ls.isEmpty then {} else
  let wanted := HashSet.ofList ls
  st.heap.fold (init := {}) fun counts key _ =>
    match key.2 with
    | .tupleSlot _ => if wanted.contains key.1 then counts.insert key.1 (counts.getD key.1 0 + 1) else counts
    | _ => counts

def heapDel (st : AState) (l : Loc) (f : CellSelector) : AState :=
  let keyCell := match f with
    | .dictKeys | .elem | .literalKey _ => true
    | _ => false
  let st := if keyedCollection l && keyCell && st.heapHas l f then markKeysChanged st l else st
  { st with heap := st.heap.erase (l, f) }

/-- An untracked location is unknown, not unreachable: `bottom` would let a
    caller prove emptiness it never established. Allocation records `empty`
    explicitly, so every genuinely fresh collection is still precise. -/
def sizeGet (st : AState) (l : Loc) : Size :=
  st.sizes.getD l .top

/-- The number of keys of the dict `l`, when its cells settle it: every key in the key summary
has a cell of its own, and each cell's key is certainly present or certainly absent. -/
def literalKeyCount (st : AState) (l : Loc) : Option Nat :=
  let others := st.heapGet l .dictKeys
  let cells := st.heap.fold (init := ([] : List AbsVal)) fun acc key v =>
    match key with
    | (l', .literalKey _) => if l' == l then v :: acc else acc
    | _ => acc
  let summaryKnown := others.isBot || (others.tags == [.tstr] && !others.strOpen &&
    others.strLits.all fun k => st.heapHas l (.literalKey k))
  let present := fun (v : AbsVal) => !v.isBot && !(Tag.tmissing ∈ v.tags)
  let absent := fun (v : AbsVal) => v.tags == [.tmissing]
  if (l.cls != .set) && summaryKnown && cells.all (fun v => present v || absent v) then
    some (cells.filter present).length
  else none

/-- The number of keys of `l`, when the state settles it. -/
def keyCount (st : AState) (l : Loc) : Option Nat :=
  match st.sizeGet l with
  | .exact n => some n
  | _ => st.literalKeyCount l

/-- Whether the number of keys of the dict or set `l` certainly differs between `before` and
`after`. An iterator over `l` made at `before` then certainly raises RuntimeError at its next
step at `after`: dict and set iterators check the size first. A change that keeps the size, such
as removing one key and adding another, may raise nothing. -/
def keysCertainlyDiffer (before after : AState) (l : Loc) : Bool :=
  keyedCollection l && l.recent &&
    match before.keyCount l, after.keyCount l, before.sizeGet l, after.sizeGet l with
    | some a, some b, _, _ => a != b
    | _, _, .exact 0, .positive | _, _, .positive, .exact 0 => true
    | _, _, _, _ => false

/-- Strong update of one location's size. -/
def sizeSet (st : AState) (l : Loc) (value : Size) : AState :=
  if value == .bottom then { st with sizes := st.sizes.erase l }
  else { st with sizes := st.sizes.insert l value }

/-- Weak update of one location's size. -/
def sizeJoin (st : AState) (l : Loc) (value : Size) : AState :=
  st.sizeSet l ((st.sizeGet l).join value)

/-- The exact element count, when it is known. -/
def sizeExact? (st : AState) (l : Loc) : Option Nat :=
  match st.sizeGet l with
  | .exact n => some n
  | _ => none

/-- Are all the index's possible values within the receiver's bounds?

    Answering this needs a length *and* an index, which is why it was owed to the
    solver: `Emptiness` gave non-emptiness only, so `xs[0]` on a two-element list
    still carried a `bounds` obligation while `t[1]` on a tuple did not.

    Two length sources. A container contributes `Size.exact`, and only from a
    single location -- a may-alias over two lists of different lengths proves
    nothing. A `str` has no location at all, so its length comes from the literal
    set, and with several literals the shortest one governs.

    Deliberately conservative in three ways: the index must be closed `int`
    literals, a `bool` index bails rather than being read as 0/1, and negative
    indices are accepted only within `-n ≤ i`, which is exactly Python's rule. -/
def indexDefinitelyInRange (st : AState) (receiver index : AbsVal) : Bool :=
  let closedInt :=
    !index.intOpen && !index.intLits.isEmpty &&
      index.tags.all (fun t => t == Tag.tint)
  if !closedInt then false
  else
    let within := fun (n : Nat) =>
      index.intLits.all (fun i => -(Int.ofNat n) ≤ i && i < Int.ofNat n)
    match receiver.locs with
    | [location] =>
      match st.sizeExact? location with
      | some n => within n
      | none => false
    | [] =>
      if receiver.tags == [Tag.tstr] && !receiver.strOpen &&
          !receiver.strLits.isEmpty then
        within (receiver.strLits.foldl
          (fun best s => min best s.length) receiver.strLits.length)
      else false
    | _ => false

/-- The emptiness that `st` records for `l` itself. -/
def recordedEmptiness (st : AState) (l : Loc) : Emptiness :=
  (st.sizeGet l).emptiness

/-- The emptiness of the dict view `l`: that of the dicts it shows (`.dictViewSource`), which
may have changed since the view was made, or its own record if it shows no dict. -/
def viewEmptiness (st : AState) (l : Loc) : Emptiness :=
  match (st.heapGet l .dictViewSource).locs with
  | [] => st.recordedEmptiness l
  | dicts => dicts.foldl (fun e d => e.join (st.recordedEmptiness d)) .bottom

/-- The current emptiness of `l`, a collection that a builtin iterator walks, as far as it bounds
the iterator's next step: a list's, dict's or set's own, a dict view's (`viewEmptiness`), and
nothing (`.bottom`) for any other collection, e.g. a tuple, whose elements never change. -/
def collectionStepEmptiness (st : AState) (l : Loc) : Emptiness :=
  match l.cls with
  | .list | .dict | .td _ | .set => st.recordedEmptiness l
  | .dictkeys | .dictvalues | .dictitems => st.viewEmptiness l
  | _ => .bottom

/-- The emptiness of `l`. A dict view has its dicts' (`viewEmptiness`). A builtin iterator's next
step reads its collection (`.iteratorSource`) as it is then, so the iterator's emptiness is its
own record joined with the collection's current emptiness: after `it = iter(xs); xs.clear()`,
`next(it)` gives nothing, although `xs` wasn't empty when `iter` made the iterator. -/
def emptinessGet (st : AState) (l : Loc) : Emptiness :=
  match l.cls with
  | .dictkeys | .dictvalues | .dictitems => st.viewEmptiness l
  | .gen => (st.heapGet l .iteratorSource).locs.foldl
    (fun e source => e.join (st.collectionStepEmptiness source)) (st.recordedEmptiness l)
  | _ => st.recordedEmptiness l

/-- Whether the component records this location at all. -/
def emptinessTracked (st : AState) (l : Loc) : Bool :=
  st.sizes.contains l

/-- Strong update of one abstract collection location.

    Setting an emptiness *forgets* any count rather than contradicting one:
    `ofEmptiness` is the coarsest size with that emptiness. A caller that knows
    the count should use `sizeSet`. -/
def emptinessSet (st : AState) (l : Loc) (value : Emptiness) : AState :=
  st.sizeSet l (Size.ofEmptiness value)

/-- Weak update of one abstract collection location. -/
def emptinessJoin (st : AState) (l : Loc) (value : Emptiness) : AState :=
  st.sizeJoin l (Size.ofEmptiness value)

/-- Straight from the map. This was a fold of `Fset.insert`, so O(E^2), and
    `join` unioned two of them -- the same shape the heap had. -/
def envKeys (st : AState) : List String :=
  st.env.keys

/-- The keys, straight from the map. This was a fold of `Fset.insert` over the
    association list, so building it was O(H^2) in the cell count -- and `join`
    called it twice before unioning the results. -/
def heapKeys (st : AState) : List (Loc × CellSelector) :=
  st.heap.keys

def emptinessKeys (st : AState) : List Loc :=
  st.sizes.keys

/-- The emptiness a state contributes to a join. An untracked location that
    the state never mentions denotes no collection there, so it contributes
    `bottom`; one the state does mention is merely unknown, so `top`. -/
def sizeContribution (st : AState) (l : Loc) : Size :=
  match st.sizes[l]? with
  | some value => value
  | none =>
    if st.heap.any (fun key _ => key.1 == l) then .top else .bottom

def emptinessContribution (st : AState) (l : Loc) : Emptiness :=
  (st.sizeContribution l).emptiness

def join (a b : AState) : AState :=
  let env := a.env.fold (init := ({} : HashMap String AbsVal))
    (fun acc x v => acc.insert x (v.join (b.env.getD x unboundV)).reduce.capLits)
  let env := b.env.fold (init := env)
    (fun acc x v =>
      if acc.contains x then acc
      else acc.insert x (v.join (a.env.getD x unboundV)).reduce.capLits)
  -- One pass over each side instead of building and unioning key sets. A key in
  -- both sides is joined once, on the second visit.
  --
  -- A per-key cell present on one path and absent on the other is a key that
  -- may not be there. `heapGet` reads an absent cell as bottom, and joining a
  -- value with bottom yields the value, which would read back as proof of
  -- presence -- so `d = {}` then `if flag: d["k"] = v` would discharge the
  -- KeyError on `d["k"]`. The may-absence is recorded explicitly instead.
  -- Only `literalKey` needs this: an absent field or element summary already
  -- means uninitialised, which the `.tuninit` marker carries.
  --
  -- Presence is cell *existence*, not a non-bottom value. A cell can exist
  -- holding bottom -- a store whose value satisfies no declared annotation
  -- leaves exactly that -- and reading bottom as absence turns a type error
  -- into a spurious KeyError.
  let mergeCell := fun (heap : HashMap (Loc × CellSelector) AbsVal)
      (other : AState) (key : Loc × CellSelector) (value : AbsVal) =>
    let joined := value.join (other.heap.getD key AbsVal.bot)
    let joined := match key.2 with
      | .literalKey _ =>
        if other.heap.contains key then joined
        else joined.join (V [.tmissing])
      | _ => joined
    heap.insert key joined.reduce.capLits
  let heap := a.heap.fold (init := ({} : HashMap (Loc × CellSelector) AbsVal))
    (fun acc key value => mergeCell acc b key value)
  let heap := b.heap.fold (init := heap)
    (fun acc key value =>
      if acc.contains key then acc else mergeCell acc a key value)
  -- A hash map's keys have no duplicates, so the union needs no `Fset.insert`, whose membership
  -- test made this quadratic in the number of tracked collections.
  let ekeys := Fset.union a.emptinessKeys b.emptinessKeys
  let sizes := ekeys.foldl (init := ({} : HashMap Loc Size))
    (fun out location =>
      let value := (a.sizeContribution location).join
        (b.sizeContribution location)
      if value == .bottom then out else out.insert location value)
  -- Both states belong to one frame.
  { a with env, heap, sizes, hasIterators := a.hasIterators || b.hasIterators }

def le (a b : AState) : Bool :=
  (Fset.union a.envKeys b.envKeys).all
    (fun x => (a.envGet x).le (b.envGet x)) &&
  a.heapKeys.all (fun (l, f) => (a.heapGet l f).le (b.heapGet l f)) &&
  a.emptinessKeys.all
    (fun location => (a.recordedEmptiness location).le
      (b.recordedEmptiness location))

/-- The prefix of the names under which a callee's state carries its caller's variables that
    point to a recent block. A block that an earlier call at the same call site made, e.g. in a
    loop, has the callee's sites (`NodeId.inFrames`). An allocation in the callee folds it into
    its summary (`foldRecent`), and the fold must rename the caller's references too, or they
    would point to the new object. No Python name starts with this prefix. -/
def callerPrefix : String := "\x01caller\x01"

/-- Rename the recent block of (site, cls) to its summary everywhere:
    environment values, heap values, heap keys, and emptiness keys.
    Colliding heap and emptiness rows join. The recency fold of
    LEAN_SPEC.md 6.1. -/
def foldRecent (st : AState) (site : NodeId) (cls : LocCls) : AState :=
  let old : Loc := ⟨site, cls, true⟩
  let new : Loc := ⟨site, cls, false⟩
  let env := st.env.fold (init := ({} : HashMap String AbsVal))
    (fun acc x v => acc.insert x (v.renameLoc old new))
  let heap := st.heap.fold
    (init := ({} : HashMap (Loc × CellSelector) AbsVal))
    (fun acc key v =>
      let l' := if key.1 = old then new else key.1
      let v' := v.renameLoc old new
      -- Renaming can collide the recent block with its own summary, and the two
      -- rows join rather than one winning.
      let joined := match acc[(l', key.2)]? with
        | some prev => (prev.join v').reduce
        | none => v'
      acc.insert (l', key.2) joined)
  let sizes := st.sizes.fold
    (init := ({} : HashMap Loc Size))
    (fun acc location value =>
      let location' := if location = old then new else location
      let previous := acc.getD location' .bottom
      let joined := previous.join value
      if joined == .bottom then acc.erase location'
      else acc.insert location' joined)
  { st with env, heap, sizes }

/-- `st`, with each location's site without its call sites (`NodeId.withoutFrames`), and the
    rows that then collide joined. Only for output: the analysis's states that are joined across
    call contexts, such as a line's state, would otherwise hold one block per context. -/
def withoutFrames (st : AState) : AState :=
  let strip := fun (l : Loc) => { l with site := l.site.withoutFrames }
  let env := st.env.fold (init := ({} : HashMap String AbsVal))
    (fun acc x v => acc.insert x v.withoutFrames)
  let heap := st.heap.fold
    (init := ({} : HashMap (Loc × CellSelector) AbsVal))
    (fun acc key v =>
      let key' := (strip key.1, key.2)
      let v' := v.withoutFrames
      acc.insert key' (match acc[key']? with
        | some prev => (prev.join v').reduce
        | none => v'))
  let sizes := st.sizes.fold
    (init := ({} : HashMap Loc Size))
    (fun acc location value =>
      let location' := strip location
      acc.insert location' ((acc.getD location' .bottom).join value))
  { st with env, heap, sizes, frames := {} }

end AState

def joinOpt : Option AState → Option AState → Option AState
  | none, b => b
  | a, none => a
  | some a, some b => some (a.join b)

def leOpt : Option AState → Option AState → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => a.le b

-- ------------------------------------------------------- statement modes

end StrataPython.Admission.PyLateV0
