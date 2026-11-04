/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Pure rules over cells: element reads across container tags, the
allocation rule (recency fold, fresh recent block, uninitialized
layout), heap reachability, and merging an exceptional flow into a
statement outcome.
-/
module

public import StrataPython.Admission.PyLateV0.Cells.Multi
public import StrataPython.Admission.PyLateV0.Engine.Exc

@[expose] public section

namespace StrataPython.Admission.PyLateV0

abbrev dictViewSourceCell : CellSelector := .dictViewSource

structure DictItemCase where
  key   : AbsVal
  value : AbsVal
deriving Repr, Inhabited

def exactDictCells (st : AState) (source : Loc) :
    List (String × AbsVal) :=
  st.heap.fold (init := []) fun out key stored =>
    let (location, cell) := key
    match cell with
    | .literalKey key =>
      if location == source then
        let present := stored.withoutTags [.tmissing]
        if present.isBot then out else (key, present) :: out
      else out
    | _ => out

/-- `exactDictCells st source` for each `source` of `sources`, in one pass over the heap, where
`exactDictCells` passes over the whole heap for each. A location's list is the one that
`exactDictCells` gives: the same cells, in the same order. -/
def exactDictCellsOf (st : AState) (sources : List Loc) :
    Std.HashMap Loc (List (String × AbsVal)) :=
  if sources.isEmpty then {} else
  let wanted := Std.HashSet.ofList sources
  st.heap.fold (init := {}) fun out key stored =>
    let (location, cell) := key
    match cell with
    | .literalKey key =>
      if wanted.contains location then
        let present := stored.withoutTags [.tmissing]
        if present.isBot then out else out.insert location ((key, present) :: out.getD location [])
      else out
    | _ => out

/-- The dicts among `sources`, whose literal-key cells a read of a view over them reads. -/
def dictSources (sources : AbsVal) : List Loc :=
  sources.locs.filter (·.cls.tag == .tdict)

/-- The literal-key cells of every dict that the views or item pairs at `locations` read
(`dictViewSourceCell`), in one pass over the heap. -/
def viewSourceCells (st : AState) (locations : List Loc) :
    Std.HashMap Loc (List (String × AbsVal)) :=
  exactDictCellsOf st (locations.flatMap fun location =>
    dictSources (st.heapGet location dictViewSourceCell))

def exactDictKeys (entries : List (String × AbsVal)) : AbsVal :=
  entries.foldl
    (fun out entry => out.join (strLitV entry.1))
    AbsVal.bot

def exactDictValues (entries : List (String × AbsVal)) : AbsVal :=
  entries.foldl
    (fun out entry => out.join entry.2)
    AbsVal.bot

/--
Read the current key summary of one dictionary location. TypedDict exact
field cells are authoritative when present, so a definitely absent optional
field does not leak back in through the declaration-wide `key` summary.
Generic dictionaries retain their smashed summary alongside exact literal
cells.
-/
def dictKeysOf (st : AState) (source : Loc) (entries : List (String × AbsVal)) : AbsVal :=
  let exact := exactDictKeys entries
  match source.cls with
  | .td _ =>
    if entries.isEmpty then st.heapGet source .dictKeys else exact
  | .dict => exact.join (st.heapGet source .dictKeys)
  | _ => AbsVal.bot

/-- `dictKeysOf` with the dict's own literal-key cells. -/
def dictKeysAt (st : AState) (source : Loc) : AbsVal :=
  dictKeysOf st source (exactDictCells st source)

/-- Current value summary, with TypedDict missing sentinels removed, given the dict's literal-key
cells `entries` (`exactDictCells`). -/
def dictValuesOf (st : AState) (source : Loc) (entries : List (String × AbsVal)) : AbsVal :=
  let exact := exactDictValues entries
  match source.cls with
  | .td _ =>
    if entries.isEmpty then
      (st.heapGet source .dictValues).withoutTags [.tmissing]
    else exact
  | .dict => exact.join (st.heapGet source .dictValues)
  | _ => AbsVal.bot

/-- `dictValuesOf` with the dict's own literal-key cells. -/
def dictValuesAt (st : AState) (source : Loc) : AbsVal :=
  dictValuesOf st source (exactDictCells st source)

/-- The keys of the dicts that `sources` may be, given their literal-key cells `cells`
(`exactDictCellsOf`). -/
def dictKeysOfSourcesIn (st : AState) (cells : Std.HashMap Loc (List (String × AbsVal)))
    (sources : AbsVal) : AbsVal :=
  -- One join of all the dicts' keys, in one pass over them (`AbsVal.joinAll`).
  let parts := (dictSources sources).map fun source => dictKeysOf st source (cells.getD source [])
  let parts := if Tag.tany ∈ sources.tags then parts ++ [anyV] else parts
  (AbsVal.joinAll parts).reduce

def dictKeysOfSources (st : AState) (sources : AbsVal) : AbsVal :=
  dictKeysOfSourcesIn st (exactDictCellsOf st (dictSources sources)) sources

/-- The values of the dicts that `sources` may be, given their literal-key cells `cells`
(`exactDictCellsOf`). -/
def dictValuesOfSourcesIn (st : AState) (cells : Std.HashMap Loc (List (String × AbsVal)))
    (sources : AbsVal) : AbsVal :=
  -- One join of all the dicts' values, in one pass over them (`AbsVal.joinAll`).
  let parts := (dictSources sources).map fun source => dictValuesOf st source (cells.getD source [])
  let parts := if Tag.tany ∈ sources.tags then parts ++ [anyV] else parts
  (AbsVal.joinAll parts).reduce

def dictValuesOfSources (st : AState) (sources : AbsVal) : AbsVal :=
  dictValuesOfSourcesIn st (exactDictCellsOf st (dictSources sources)) sources

/--
The relational part of an items view. Exact literal-key cells and TypedDict
field cells remain paired here; callers that cannot consume alternatives use
the sound smashed key/value summaries instead.
-/
def dictItemCasesOfSources (cells : Std.HashMap Loc (List (String × AbsVal)))
    (sources : AbsVal) : List DictItemCase := Id.run do
  let mut out : List DictItemCase := []
  for source in sources.locs do
    if source.cls.tag == .tdict then
      for (key, value) in cells.getD source [] do
        out := out ++ [{ key := strLitV key, value }]
  return out

def dictViewItemCases (st : AState) (view : AbsVal) :
    List DictItemCase := Id.run do
  let items := view.locs.filter (·.cls == .dictitems)
  let cells := viewSourceCells st items
  let mut out : List DictItemCase := []
  for location in items do
    let sources := st.heapGet location dictViewSourceCell
    out := out ++ dictItemCasesOfSources cells sources
  return out

/-- The elements of the dict view at `location`, given the literal-key cells `cells` of the dicts
that it reads (`viewSourceCells`). -/
def dictViewElementsIn (st : AState) (cells : Std.HashMap Loc (List (String × AbsVal)))
    (location : Loc) : AbsVal :=
  let sources := st.heapGet location dictViewSourceCell
  if sources.isBot then
    st.heapGet location .elem
  else
    match location.cls with
    | .dictkeys => dictKeysOfSourcesIn st cells sources
    | .dictvalues => dictValuesOfSourcesIn st cells sources
    | .dictitems =>
      let keys := dictKeysOfSourcesIn st cells sources
      let values := dictValuesOfSourcesIn st cells sources
      if keys.isBot || values.isBot then AbsVal.bot
      else st.heapGet location .elem
    | _ => AbsVal.bot

/--
Element value of an iterable (the may-join over its locations), where
`generatorElements` gives those of a generator or iterator location.

Dictionary views dereference the source dictionary on every query, so a mutation between a view's
creation and its iteration is visible.
-/
def elementsWith (st : AState) (generatorElements : Loc → AbsVal) (v : AbsVal) : AbsVal :=
    Id.run do
  let mut out : AbsVal := AbsVal.bot
  for t in v.tags do
    match t with
    | .tlist | .tset =>
      for l in v.locs do
        if l.cls.tag == t then
          out := out.join (st.heapGet l .elem)
    | .tgen =>
      for l in v.locs do
        if l.cls.tag == t then
          out := out.join (generatorElements l)
    -- A pair of `d.items()` holds what the dict held since its view was made, in its own cells
    -- (`AState.joinIntoItemPairs`), as every other tuple does.
    | .ttuple =>
      for l in v.locs do
        if l.cls == .tuple then
          out := out.join (st.heapGet l .elem)
    | .tdictkeys | .tdictitems | .tdictvalues =>
      let views := v.locs.filter (·.cls.tag == t)
      let cells := viewSourceCells st views
      for l in views do
        out := out.join (dictViewElementsIn st cells l)
    | .trange => out := out.join (V [.tint])
    | .tstr => out := out.join (V [.tstr])
    -- A bytes object's elements are ints, e.g. `list(b"ab")` is `[97, 98]`.
    | .tbytes => out := out.join (V [.tint])
    | .tdict =>
      for l in v.locs do
        if l.cls.tag == .tdict then
          out := out.join (st.heapGet l .dictKeys)
    | .tany => out := out.join anyV
    | _ => pure ()
  return out.reduce

/-- The values that a step of the iterator or generator `l` may give: the elements it holds, and
for a builtin iterator also the elements that its collection (`.iteratorSource`) holds now. A
builtin iterator over a list, a dict, a set or a dict view reads the collection at each step, so
after `it = iter(xs); xs.append("s")`, `next(it)` may give `"s"`. -/
def iteratorElements (st : AState) (l : Loc) : AbsVal :=
  let held := st.heapGet l .elem
  let source := st.heapGet l .iteratorSource
  if source.isBot then held
  -- `iter` of an iterator returns the iterator, so no builtin iterator walks one.
  else (held.join (elementsWith st (fun _ => AbsVal.bot) source)).reduce

/-- Element value of an iterable (`elementsWith`), with each iterator's elements as
`iteratorElements` gives them. -/
def elemOf (st : AState) (v : AbsVal) : AbsVal :=
  elementsWith st (iteratorElements st) v

def LocCls.tracksEmptiness : LocCls -> Bool
  | .list | .dict | .dictkeys | .dictitems | .dictvalues
  | .set | .tuple | .range | .gen | .td _ => true
  | .obj _ => false

/-- The singleton criterion for a sound strong collection update. -/
def isStrongCollectionTarget (receiver : AbsVal) (location : Loc) : Bool :=
  receiver.tags == [location.cls.tag] &&
  receiver.locs == [location] &&
  location.recent &&
  !receiver.witness

/-- Strong emptiness update for a location known to denote one object. -/
def strongEmptinessUpdate (st : AState) (location : Loc)
    (value : Emptiness) : AState :=
  st.emptinessSet location value

/-- Weak emptiness update for a summary or may-target location. -/
def weakEmptinessUpdate (st : AState) (location : Loc)
    (value : Emptiness) : AState :=
  st.emptinessJoin location value

/-- Strong size update. Unlike `strongEmptinessUpdate` this keeps the count, so a
    literal can record how many elements it has. -/
def strongSizeUpdate (st : AState) (location : Loc) (value : Size) : AState :=
  st.sizeSet location value

def weakSizeUpdate (st : AState) (location : Loc) (value : Size) : AState :=
  st.sizeJoin location value

/--
Apply one collection operation's emptiness postcondition.  A complete recent
singleton is updated strongly.  Every location in a may-target receiver is
updated weakly, preserving the possibility that another location was chosen.
-/
def updateCollectionEmptiness (st : AState) (receiver : AbsVal)
    (cls : LocCls) (value : Emptiness) : AState := Id.run do
  let mut out := st
  for location in receiver.locs do
    if location.cls == cls then
      if isStrongCollectionTarget receiver location then
        out := strongEmptinessUpdate out location value
      else
        out := weakEmptinessUpdate out location value
  return out

/-- `st` after an iterator or generator was allocated at `location`: it gives elements when
`nonempty`, and else elements or none (`.top`). An iterator that may give nothing may still give
elements: its allocation's `.empty` would say that it gives none. -/
def iteratorAllocated (st : AState) (location : Loc) (nonempty : Bool) : AState :=
  strongEmptinessUpdate st location (if nonempty then .nonempty else .top)

/-- `st` after a step that gave an element, of one of the iterators or generators that `iterator`
may be: that iterator may have more elements or none (`.top`). -/
def iteratorStepped (st : AState) (iterator : AbsVal) : AState :=
  updateCollectionEmptiness st iterator .gen .top

/-- `st` after the iterator or generator that `iterator` may be ran out. The write is strong only
where `iterator` is that one iterator, so that a value that may be one of several iterators, or a
location that stands for several, keeps what the others may still give. -/
def iteratorExhausted (st : AState) (iterator : AbsVal) : AState :=
  updateCollectionEmptiness st iterator .gen .empty

/-- Set a collection's size, strongly where the write is a strong update. A
    may-target gets a weak update, so joining two lists of different lengths
    lands on `positive` rather than a count neither of them has. -/
def updateCollectionSize (st : AState) (receiver : AbsVal)
    (cls : LocCls) (value : Size) : AState := Id.run do
  let mut out := st
  for location in receiver.locs do
    if location.cls == cls then
      if isStrongCollectionTarget receiver location then
        out := strongSizeUpdate out location value
      else
        out := weakSizeUpdate out location value
  return out

def collectionBecomesEmpty (st : AState) (receiver : AbsVal)
    (cls : LocCls) : AState :=
  updateCollectionEmptiness st receiver cls .empty

def collectionBecomesNonempty (st : AState) (receiver : AbsVal)
    (cls : LocCls) : AState :=
  updateCollectionEmptiness st receiver cls .nonempty

def collectionBecomesMaybeEmpty (st : AState) (receiver : AbsVal)
    (cls : LocCls) : AState :=
  updateCollectionEmptiness st receiver cls .top

/-- `st` after a write that may or may not put an element into the collection `receiver`: each of
its locations of class `cls` is what it was, or nonempty. -/
def collectionMayBecomeNonempty (st : AState) (receiver : AbsVal)
    (cls : LocCls) : AState := Id.run do
  let mut out := st
  for location in receiver.locs do
    if location.cls == cls then
      out := weakEmptinessUpdate out location .nonempty
  return out


/-- A fresh object of class `cls` at `site`: its value, the state that holds it, and its
    location, which callers use for the object's cells. The location includes the frame's call
    sites (`AState.recentAt`), so a caller must not build it from `site` itself. -/
def allocate (st : AState) (site : NodeId) (cls : LocCls)
    (layout : Fset String) : AbsVal × AState × Loc := Id.run do
  let l := st.recentAt site cls
  let st := st.foldRecent l.site cls
  -- reset the fresh block's edges
  let mut st := { st with
    heap := st.heap.filter (fun key _ => key.1 != l)
    sizes := st.sizes.filter (fun location _ => location != l) }
  for f in layout do
    st := st.heapSet l (.field f) (V [.tuninit])
  if cls.tracksEmptiness then
    st := st.emptinessSet l .empty
  return (V [cls.tag] (locs := [l]), st, l)


/-- Locations reachable from a set of root values through the heap.

    The points-to edges are built once, in a single pass, and the fixpoint walks
    them. Before, each round scanned the whole heap once per root, so the cost was
    O(rounds x roots x cells). -/
partial def reachableLocs (st : AState) (roots : Fset Loc) : Fset Loc :=
  -- A dict's `.itemPairs` cell names the pairs of its `items()` views, which the dict doesn't hold.
  let edges : Std.HashMap Loc (Fset Loc) :=
    st.heap.fold (init := {}) fun acc key value =>
      if key.2 == .itemPairs then acc
      else acc.insert key.1 (Fset.union value.locs (acc.getD key.1 []))
  let rec walk (frontier : List Loc) (seen : Fset Loc) : Fset Loc :=
    match frontier with
    | [] => seen
    | l :: rest =>
      let next := (edges.getD l []).filter (fun target => !(target ∈ seen))
      walk (next ++ rest) (Fset.union next seen)
  walk roots roots


def withExc (m : AMulti) (e : Exc) : AMulti :=
  if e.isEmpty then m
  else { m with
    excSt := joinOpt m.excSt e.st
    excs := Fset.union e.tags m.excs }

end StrataPython.Admission.PyLateV0
