/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
rules for the builtin leaf surface.

Protocol-sensitive operations remain behind Services; these plans own the
ordered leaf transfers and construction effects that need no class-table
inspection.
-/
module

public import StrataPython.Admission.PyLateV0.RuleLang.Dispatch
meta import StrataPython.Admission.PyLateV0.RuleLang.Compile

@[expose] public section

namespace StrataPython.Admission.PyLateV0.RuleDriven

open StrataPython.Admission.PyLateV0

def positional (name : String) (required : Bool := true) : Parameter :=
  ⟨name, .positionalOnly, required⟩

def keywordOnly (name : String) (required : Bool := true) : Parameter :=
  ⟨name, .keywordOnly, required⟩

/-- A parameter that a call may pass by position or by keyword, e.g. `s.split(maxsplit=1)`. -/
def keywordable (name : String) (required : Bool := true) : Parameter :=
  ⟨name, .positionalOrKeyword, required⟩

def receiver : ValueExpr := .read .receiver
def parameter (name : String) : ValueExpr := .read (.parameter name)

def methodRuleWith (tag : Tag) (name : String)
    (signature : Signature) (body : Plan)
    (contracts : List (String × ArgContract) := []) : Rule :=
  { key := .method tag name
    callable := { signature, body, contracts } }

def methodRule (tag : Tag) (name : String)
    (parameters : List Parameter) (body : Plan)
    (contracts : List (String × ArgContract) := []) : Rule :=
  methodRuleWith tag name { parameters } body contracts

def functionRuleWith (name : String) (signature : Signature)
    (body : Plan) (contracts : List (String × ArgContract) := []) : Rule :=
  { key := .function name
    callable := { signature, body, contracts } }

def functionRule (name : String) (parameters : List Parameter)
    (body : Plan) (contracts : List (String × ArgContract) := []) : Rule :=
  functionRuleWith name { parameters } body contracts

/-- CPython's index conversion, used for every integral builtin argument. -/
def index : ArgContract := .supportsIndex
def str : ArgContract := .string
/-- A slice bound of a search, e.g. `start` of `s.find(x, start)`: None, or an index. -/
def bound : ArgContract := .optional .supportsIndex
/-- A bytes-like argument, e.g. the `old` of `b.replace(old, new)`. -/
def bytesLike : ArgContract := .bytesLike false false
def optionalStr : ArgContract := .optional .string

def normalOrRaise (value : ValueExpr) (cls : String) : Plan :=
  .alternatives [
    .normal value,
    .raise (RaiseSpec.machine cls)
  ]

/-- `body`, and a RecursionError when comparing the argument `value` with the receiver's
elements may recurse too deeply (`withinComparisonNesting`), as in `count`, `index` and
`remove`. -/
def comparingElements (value : String) (body : Plan) : Plan :=
  let checked := .require (.withinComparisonNesting (.elements .receiver) (parameter value))
    (RaiseSpec.machine "RecursionError") body
  -- An element or a value of unknown type compares by its own `__eq__`, which may run any code.
  let unknown := Plan.obligate "dispatch-any" "comparing elements that may be of unknown type"
    checked
  .branch (.mayHoldAny receiver) unknown
    (.branch (.mayHoldAny (parameter value)) unknown checked)

/-- A normal completion, or a raise of any exception class (`anyRaisableClasses`). -/
def normalOrRaiseAny (value : ValueExpr) : Plan :=
  .alternatives [.normal value, .raise { kind := .machine, classes := [], anyClass := true }]

def fresh (cls : LocCls)
    (initializers : List (CellSelector × ValueExpr) := []) : Plan :=
  .allocate cls initializers (.normal (.read (.local 0)))

def invokeBuiltin (operation : Operation) : Plan :=
  .invoke { operation, forwardInput := true }
    (.normal (.read (.local 0)))

def invokeDictMethod (method : DictMethod) : Plan :=
  .invoke {
      operation := .dictMethod method
      receiver := some receiver
      forwardInput := true
    } (.normal (.read (.local 0)))

def opaqueMethodRuleBase (method : OpaqueBuiltinMethod)
    (signature : Signature) : Rule :=
  {
    key := .method method.receiver method.name
    callable := {
      signature
      body := .invoke {
          operation := .opaqueBuiltinMethod method
          receiver := some receiver
          forwardInput := true
        } (.normal (.read (.local 0)))
      isOpaque := true
    }
  }

def opaqueMethodRule (method : OpaqueBuiltinMethod)
    (signature : Signature)
    (contracts : List (String × ArgContract) := []) : Rule :=
  let rule := opaqueMethodRuleBase method signature
  { rule with callable := { rule.callable with contracts } }

def knownMethodRule (method : OpaqueBuiltinMethod)
    (signature : Signature)
    (contracts : List (String × ArgContract) := []) : Rule :=
  let rule := opaqueMethodRule method signature contracts
  { rule with callable := { rule.callable with isOpaque := false } }

def listAppendRule : Rule :=
  methodRule .tlist "append" [positional "object"]
    (.mutate (.grow receiver .list (.fixed .elem) (parameter "object"))
      (.normal .none))
    [("object", .any)]

/-- `insert` converts its index before it may mutate the list. -/
def listInsertRule : Rule :=
  methodRule .tlist "insert"
    [positional "index", positional "object"]
    (.require (.fitsIndexSize (parameter "index")) (RaiseSpec.machine "OverflowError") <|
      .mutate (.grow receiver .list (.fixed .elem) (parameter "object"))
      (.normal .none))
    [("index", index), ("object", .any)]

def listExtendRule : Rule :=
  methodRule .tlist "extend" [positional "iterable"]
    (.mutate
      (.grow receiver .list (.fixed .elem) (.elements (.parameter "iterable")))
      (.normal .none))
    [("iterable", .materialized .iterable (lengthHint := true))]

/-- A removal may leave the collection empty: its size becomes unknown. -/
def mayBecomeEmpty (cls : LocCls) (next : Plan) : Plan :=
  .mutate (.emptiness receiver cls .top) next

/-- An empty list always raises; a nonempty one raises only when an explicit
    index can be out of range. A removal may leave the list empty. -/
def listPopRule : Rule :=
  methodRule .tlist "pop" [positional "index" false]
    (.branch (.definitelyEmpty receiver)
      (.raise (RaiseSpec.machine "IndexError"))
      (.branch (.definitelyNonempty receiver)
        (.branch (.supplied "index")
          (mayBecomeEmpty .list (normalOrRaise (.elements .receiver) "IndexError"))
          (mayBecomeEmpty .list (.normal (.elements .receiver))))
        (mayBecomeEmpty .list (normalOrRaise (.elements .receiver) "IndexError"))))
    [("index", index)]

def listRemoveRule : Rule :=
  methodRule .tlist "remove" [positional "value"]
    (comparingElements "value" (mayBecomeEmpty .list (normalOrRaise .none "ValueError")))
    [("value", .any)]

def listClearRule : Rule :=
  methodRule .tlist "clear" [] <|
    .mutate (.clear receiver .list (.fixed .elem)) (.normal .none)

def listCopyRule : Rule :=
  methodRule .tlist "copy" [] <|
    fresh .list [(.elem, .elements .receiver)]

def listCountRule : Rule :=
  methodRule .tlist "count" [positional "value"] (comparingElements "value" (.normal .int))
    [("value", .invokesHook "__eq__")]

def listIndexRule : Rule :=
  methodRule .tlist "index" [
      positional "value",
      positional "start" false,
      positional "stop" false
    ] (comparingElements "value" <|
        -- The ValueError's message is built with `repr(value)`, which recurses into a deeply
        -- nested value even when no element is compared with it, e.g. `[1].index(t)`.
        .require (.withinNestingLimit (parameter "value")) (RaiseSpec.machine "RecursionError")
          (normalOrRaise .int "ValueError"))
    [("value", .any), ("start", index), ("stop", index)]

def listSortRule : Rule :=
  methodRule .tlist "sort" [
      keywordOnly "key" false,
      keywordOnly "reverse" false
    ] (.branch (.supplied "key")
        -- A key function may raise any exception class.
        (normalOrRaiseAny .none)
        -- Elements that don't compare raise TypeError, and a user `__lt__` may raise any
        -- exception class.
        (.branch (.orderableElements receiver) (.normal .none) (normalOrRaiseAny .none)))
    [("key", .optional .callableOrNone), ("reverse", .truthValue)]

def listReverseRule : Rule :=
  methodRule .tlist "reverse" [] (.normal .none)

def setAddRule : Rule :=
  methodRule .tset "add" [positional "element"]
    (.mutate (.grow receiver .set (.fixed .elem) (parameter "element"))
      (.normal .none))
    [("element", .hashable)]

def setDiscardRule : Rule :=
  methodRule .tset "discard" [positional "element"] (mayBecomeEmpty .set (.normal .none))
    [("element", .setElement)]

def setRemoveRule : Rule :=
  methodRule .tset "remove" [positional "element"]
    (mayBecomeEmpty .set (normalOrRaise .none "KeyError"))
    [("element", .setElement)]

def setPopRule : Rule :=
  methodRule .tset "pop" []
    (.branch (.definitelyEmpty receiver)
      (.raise (RaiseSpec.machine "KeyError"))
      (.branch (.definitelyNonempty receiver)
        (mayBecomeEmpty .set (.normal (.elements .receiver)))
        (mayBecomeEmpty .set (normalOrRaise (.elements .receiver) "KeyError"))))

def setClearRule : Rule :=
  methodRule .tset "clear" [] <|
    .mutate (.clear receiver .set (.fixed .elem)) (.normal .none)

def setCopyRule : Rule :=
  methodRule .tset "copy" [] <|
    fresh .set [(.elem, .elements .receiver)]

def variadicSetResultRule (name : String) : Rule :=
  { key := .method .tset name
    callable := {
      signature := { varPos := true }
      body := fresh .set [
        (.elem, .join (.elements .receiver) .argumentElements)
      ]
      variadic := some (.iterableOf .hashable)
    } }

def setUnionRule : Rule := variadicSetResultRule "union"
def setIntersectionRule : Rule := variadicSetResultRule "intersection"
def setDifferenceRule : Rule := variadicSetResultRule "difference"

def setSymmetricDifferenceRule : Rule :=
  methodRule .tset "symmetric_difference" [positional "other"]
    (fresh .set [
      (.elem, .join (.elements .receiver)
        (.elements (.parameter "other")))
    ])
    [("other", .iterableOf .hashable)]

/-- Removal keeps a sound over-approximation of the element summary and gives
    up cardinality: the receiver may end up empty. -/
def setRemovalUpdateRule (name : String) : Rule :=
  { key := .method .tset name
    callable := {
      signature := { varPos := true }
      body := .mutate (.emptiness receiver .set .top) (.normal .none)
      variadic := some (.iterableOf .hashable)
    } }

def setDifferenceUpdateRule : Rule :=
  setRemovalUpdateRule "difference_update"

def setIntersectionUpdateRule : Rule :=
  setRemovalUpdateRule "intersection_update"

/-- The symmetric difference may add the operand's elements and may remove
    the receiver's, so the summary grows and cardinality is unknown. -/
def setSymmetricDifferenceUpdateRule : Rule :=
  methodRule .tset "symmetric_difference_update" [positional "other"]
    (.mutate (.grow receiver .set (.fixed .elem) (.elements (.parameter "other")))
      (.mutate (.emptiness receiver .set .top) (.normal .none)))
    [("other", .iterableOf .hashable)]

def setUpdateRule : Rule :=
  { key := .method .tset "update"
    callable := {
      signature := { varPos := true }
      body := .mutate (.grow receiver .set (.fixed .elem) .argumentElements)
        (.normal .none)
      variadic := some (.iterableOf .hashable)
    } }

def setPredicateRule (name : String) : Rule :=
  methodRule .tset name [positional "other"] (.normal .bool)
    [("other", .iterableOf .hashable)]

def setIsSubsetRule : Rule := setPredicateRule "issubset"
def setIsSupersetRule : Rule := setPredicateRule "issuperset"
def setIsDisjointRule : Rule := setPredicateRule "isdisjoint"

def countRule (tag : Tag) : Rule :=
  methodRule tag "count" [positional "value"] (comparingElements "value" (.normal .int))
    [("value", .any)]

def indexRule (tag : Tag) : Rule :=
  methodRule tag "index" [
      positional "value",
      positional "start" false,
      positional "stop" false
    ] (comparingElements "value" (normalOrRaise .int "ValueError"))
    [("value", .any), ("start", index), ("stop", index)]

def tupleCountRule : Rule := countRule .ttuple
def tupleIndexRule : Rule := indexRule .ttuple
def rangeCountRule : Rule := countRule .trange
def rangeIndexRule : Rule :=
  -- A value of unknown type compares by its own `__eq__`, which may run any code.
  let found := normalOrRaise .int "ValueError"
  methodRule .trange "index" [positional "value"]
    (.branch (.mayHoldAny (parameter "value"))
      (.obligate "dispatch-any" "comparing elements that may be of unknown type" found) found)
    [("value", .any)]

def dictMethodRule (method : DictMethod) (signature : Signature)
    (contracts : List (String × ArgContract) := []) : Rule :=
  methodRuleWith .tdict method.name signature (invokeDictMethod method)
    contracts

def dictGetRule : Rule :=
  dictMethodRule .get {
    parameters := [positional "key", positional "default" false]
  } [("key", .hashable), ("default", .any)]

/-- An empty dict returns the default, or raises KeyError, without hashing the key, so
    `{}.pop([1], 0)` is 0. `executePop` raises the TypeError of an unhashable key. -/
def dictPopRule : Rule :=
  dictMethodRule .pop {
    parameters := [positional "key", positional "default" false]
  } [("key", .mayHash), ("default", .any)]

def dictKeysRule : Rule := dictMethodRule .keys {}
def dictValuesRule : Rule := dictMethodRule .values {}
def dictItemsRule : Rule := dictMethodRule .items {}

def dictSetdefaultRule : Rule :=
  dictMethodRule .setdefault {
    parameters := [positional "key", positional "default" false]
  } [("key", .hashable), ("default", .any)]

def dictUpdateRule : Rule :=
  dictMethodRule .update {
    parameters := [positional "mapping" false]
    varKw := true
  } [("mapping", .mappingPairsInto)]

def dictCopyRule : Rule := dictMethodRule .copy {}

def dictFromkeysRule : Rule :=
  dictMethodRule .fromkeys {
    parameters := [positional "iterable", positional "value" false]
  } [("iterable", .iterableOf .hashable), ("value", .any)]

def dictClearRule : Rule := dictMethodRule .clear {}

/-- `str.translate` looks the table up per character. The lookup hook carries
    its own exceptions; an unusable replacement is a TypeError. -/
def strTranslateRule : Rule :=
  methodRule .tstr "translate" [positional "table"]
    (.alternatives [
      .normal .str,
      .raise (RaiseSpec.machine "TypeError")
    ])
    [("table", .invokesHook "__getitem__")]

/-- Resuming a generator runs body code, so every outcome the body can produce
    stays possible: the next yielded value, exhaustion, or a body exception.
    The element summary stands in for the yielded value. -/
def genSendRule : Rule :=
  methodRule .tgen "send" [positional "value"]
    (.alternatives [
      .normal (.elements .receiver),
      .raise (RaiseSpec.machine "StopIteration"),
      .raise (RaiseSpec.machine "TypeError")
    ])
    [("value", .any)]

-- `close` is deliberately not rule data. Its outcomes include whatever the
-- analyzed generator's `finally` blocks raise, which is a property of the
-- program and not of the rule, so it is dispatched as a known method
-- (`KnownMethods.executeGeneratorClose`) where the tracked per-site generator
-- exceptions are reachable.

/-- `throw` injects an exception at the suspension point: the injected class
    propagates unless the body handles it, in which case the generator may
    yield again or finish. -/
def genThrowRule : Rule :=
  methodRule .tgen "throw" [
      positional "typ",
      positional "val" false
    ]
    (.alternatives [
      .normal (.elements .receiver),
      .raise (RaiseSpec.ofOperand "typ"),
      .raise (RaiseSpec.machine "StopIteration"),
      .raise (RaiseSpec.machine "RuntimeError"),
      .raise (RaiseSpec.machine "TypeError")
    ])
    [("typ", .any), ("val", .any)]

/-- Replacement-field evaluation can fail on the format string itself, on a
    missing key or index, or in a `__format__` hook. -/
def formatOutcomes : Plan :=
  .alternatives [
    .normal .str,
    .raise (RaiseSpec.machine "ValueError"),
    .raise (RaiseSpec.machine "KeyError"),
    .raise (RaiseSpec.machine "IndexError"),
    .raise (RaiseSpec.machine "TypeError"),
    .raise (RaiseSpec.machine "AttributeError")
  ]

/-- `encode` produces bytes. An unknown codec is a LookupError and an
    unencodable character a UnicodeEncodeError; neither can be ruled out
    without a codec and character-set domain. -/
def strFormatMapRule : Rule :=
  methodRule .tstr "format_map" [positional "mapping"]
    (.require (.withinNestingLimit (parameter "mapping")) (RaiseSpec.machine "RecursionError")
      formatOutcomes)
    [("mapping", .invokesHook "__getitem__")]

def strEncodeRule : Rule :=
  methodRule .tstr "encode" [
      keywordable "encoding" false,
      keywordable "errors" false
    ]
    (.alternatives [
      .normal .bytes,
      .raise (RaiseSpec.machine "LookupError"),
      .raise (RaiseSpec.machine "UnicodeEncodeError")
    ])
    [("encoding", str), ("errors", str)]

def opaqueBuiltinMethodRules : List Rule :=
  [
    knownMethodRule .dictPopitem {},

    -- `close` cannot be plan data: its outcomes include whatever the analyzed
    -- generator's `finally` blocks raise, which is a property of the program.
    -- Routed here so `KnownMethods.executeGeneratorClose` runs, where the
    -- tracked per-site generator exceptions are reachable.
    knownMethodRule .genClose {},


    knownMethodRule .strMaketrans (contracts :=
      [("x", .any), ("y", .any), ("z", .any)]) {
      parameters := [
        positional "x",
        positional "y" false,
        positional "z" false
      ]
    },
    knownMethodRule .strPartition {
      parameters := [positional "sep"]
    } [("sep", .separatorString .tstr)],
    knownMethodRule .strRpartition {
      parameters := [positional "sep"]
    } [("sep", .separatorString .tstr)],




  ]

def stringZeroRule (name : String) (result : ValueExpr) : Rule :=
  methodRule .tstr name [] (.normal result)

def stringOneRule (name parameterName : String)
    (result : ValueExpr)
    (contract : ArgContract := .string) : Rule :=
  methodRule .tstr name [positional parameterName] (.normal result)
    [(parameterName, contract)]

/-- `strip`/`lstrip`/`rstrip`: the separator set is absent, None, or a string. -/
def stringCharsRule (name : String) : Rule :=
  methodRule .tstr name [positional "chars" false] (.normal .str)
    [("chars", optionalStr)]

/-- Search-with-bounds shape: a string needle and index-converted bounds. -/
def stringBoundsRule (name needle : String)
    (result : ValueExpr) (needleContract : ArgContract := .string) : Rule :=
  methodRule .tstr name [
      positional needle,
      positional "start" false,
      positional "end" false
    ] (.normal result)
    [(needle, needleContract), ("start", bound), ("end", bound)]

def stringBoundsRaiseRule (name : String) : Rule :=
  methodRule .tstr name [
      positional "sub",
      positional "start" false,
      positional "end" false
    ] (normalOrRaise .int "ValueError")
    [("sub", str), ("start", bound), ("end", bound)]

def stringRules : List Rule :=
  [
    stringZeroRule "upper" .str,
    stringZeroRule "lower" .str,
    stringCharsRule "strip",
    stringCharsRule "lstrip",
    stringCharsRule "rstrip",
    stringZeroRule "title" .str,
    stringZeroRule "capitalize" .str,
    stringZeroRule "casefold" .str,
    stringZeroRule "swapcase" .str,
    methodRule .tstr "replace" [
      positional "old",
      positional "new",
      positional "count" false
    ] (.normal .str)
      [("old", str), ("new", str), ("count", index)],
    stringOneRule "join" "iterable" .str (.materialized (.iterableOf .string) (lengthHint := true)),
    { key := .method .tstr "format"
      callable := {
        signature := { varPos := true, varKw := true }
        body := .require (.withinNestingLimit .allArguments) (RaiseSpec.machine "RecursionError")
          formatOutcomes
        variadic := some (.invokesHook "__format__")
      } },
    stringOneRule "removeprefix" "prefix" .str,
    stringOneRule "removesuffix" "suffix" .str,
    methodRule .tstr "ljust"
      [positional "width", positional "fillchar" false] (.normal .str)
      [("width", index), ("fillchar", .fillCharacter)],
    methodRule .tstr "rjust"
      [positional "width", positional "fillchar" false] (.normal .str)
      [("width", index), ("fillchar", .fillCharacter)],
    methodRule .tstr "center"
      [positional "width", positional "fillchar" false] (.normal .str)
      [("width", index), ("fillchar", .fillCharacter)],
    stringOneRule "zfill" "width" .str index,
    methodRule .tstr "expandtabs" [keywordable "tabsize" false]
      (.normal .str) [("tabsize", index)],
    stringBoundsRule "startswith" "prefix" .bool .stringOrTupleOfStrings,
    stringBoundsRule "endswith" "suffix" .bool .stringOrTupleOfStrings,
    stringZeroRule "isalnum" .bool,
    stringZeroRule "isalpha" .bool,
    stringZeroRule "isascii" .bool,
    stringZeroRule "isdecimal" .bool,
    stringZeroRule "isdigit" .bool,
    stringZeroRule "isidentifier" .bool,
    stringZeroRule "islower" .bool,
    stringZeroRule "isnumeric" .bool,
    stringZeroRule "isprintable" .bool,
    stringZeroRule "isspace" .bool,
    stringZeroRule "istitle" .bool,
    stringZeroRule "isupper" .bool,
    stringBoundsRule "count" "sub" .int,
    stringBoundsRule "find" "sub" .int,
    stringBoundsRule "rfind" "sub" .int,
    stringBoundsRaiseRule "index",
    stringBoundsRaiseRule "rindex",
    methodRule .tstr "split"
      [keywordable "sep" false, keywordable "maxsplit" false]
      (fresh .list [(.elem, .str)])
      [("maxsplit", index), ("sep", .optional (.separatorString .tstr))],
    methodRule .tstr "rsplit"
      [keywordable "sep" false, keywordable "maxsplit" false]
      (fresh .list [(.elem, .str)])
      [("maxsplit", index), ("sep", .optional (.separatorString .tstr))],
    methodRule .tstr "splitlines" [keywordable "keepends" false]
      (fresh .list [(.elem, .str)])
      [("keepends", .truthValue)]
  ]

-- ------------------------------------------------------------------ bytes

/-- The `bytes` method surface. It was the whole of `unmodeled-surface`: 42 names
    reachable through `str.encode` with no rule, so every call widened to `any`.
    Sound, and precision left on the floor.

    Every result type and raise below was read out of CPython 3.13 rather than
    assumed to mirror `str`, because they do not mirror it everywhere: `decode`
    yields a `str` and can raise `UnicodeDecodeError`, `hex` yields a `str`, and
    `fromhex` and `maketrans` are static and raise `ValueError` on bad input.
    `tests/known_methods_oracle.py` keeps the name list honest; these rules make
    the names mean something. -/
def bytesZeroRule (name : String) (result : ValueExpr) : Rule :=
  methodRule .tbytes name [] (.normal result)

def bytesStripRule (name : String) : Rule :=
  methodRule .tbytes name [positional "chars" false] (.normal .bytes)
    [("chars", .optional bytesLike)]

/-- Search with bounds. `index` and `rindex` raise where `find` and `rfind`
    return -1, which is the one asymmetry in this family. The needle is bytes-like or a byte
    value, e.g. `b.count(97)`. -/
def bytesSearchRule (name : String) (raises : Bool) : Rule :=
  methodRule .tbytes name [
      positional "sub",
      positional "start" false,
      positional "end" false
    ] (if raises then normalOrRaise .int "ValueError" else .normal .int)
    [("sub", .bytesLike true false), ("start", bound), ("end", bound)]

def bytesPadRule (name : String) : Rule :=
  methodRule .tbytes name [
      positional "width",
      positional "fillchar" false
    ] (.branch (.supplied "fillchar")
        -- A fill that isn't one byte, e.g. `b"xy"`, raises TypeError.
        (normalOrRaise .bytes "TypeError")
        (.normal .bytes))
    [("width", index), ("fillchar", .optional bytesLike)]

/-- An empty separator is a `ValueError` here too, so this takes the separator
    contract rather than `.any`, which had admitted only a normal completion. -/
def bytesPartitionRule (name : String) : Rule :=
  methodRule .tbytes name [positional "sep"]
    (fresh .tuple [(.tupleSlot 0, .bytes), (.tupleSlot 1, .bytes),
                   (.tupleSlot 2, .bytes), (.elem, .bytes)])
    [("sep", .separatorString .tbytes)]

/-- An empty separator is a `ValueError`, which the separator contract states. -/
def bytesSplitRule (name : String) : Rule :=
  methodRule .tbytes name
    [keywordable "sep" false, keywordable "maxsplit" false]
    (fresh .list [(.elem, .bytes)])
    [("sep", .optional (.separatorString .tbytes)), ("maxsplit", index)]

def bytesRules : List Rule :=
  [ bytesZeroRule "capitalize" .bytes,
    bytesZeroRule "lower" .bytes,
    bytesZeroRule "upper" .bytes,
    bytesZeroRule "title" .bytes,
    bytesZeroRule "swapcase" .bytes,
    bytesZeroRule "isalnum" .bool,
    bytesZeroRule "isalpha" .bool,
    bytesZeroRule "isascii" .bool,
    bytesZeroRule "isdigit" .bool,
    bytesZeroRule "islower" .bool,
    bytesZeroRule "isspace" .bool,
    bytesZeroRule "istitle" .bool,
    bytesZeroRule "isupper" .bool,
    -- A separator that isn't one character, or a `bytes_per_sep` that isn't an int, raises.
    methodRule .tbytes "hex" [keywordable "sep" false, keywordable "bytes_per_sep" false]
      (.branch (.supplied "sep")
        (.alternatives [
          .normal .str,
          .raise (RaiseSpec.machine "TypeError"),
          .raise (RaiseSpec.machine "ValueError")
        ])
        (.normal .str))
      [("bytes_per_sep", index)],
    bytesStripRule "strip",
    bytesStripRule "lstrip",
    bytesStripRule "rstrip",
    bytesSearchRule "find" false,
    bytesSearchRule "rfind" false,
    bytesSearchRule "index" true,
    bytesSearchRule "rindex" true,
    bytesSearchRule "count" false,
    bytesPadRule "ljust",
    bytesPadRule "rjust",
    bytesPadRule "center",
    bytesPartitionRule "partition",
    bytesPartitionRule "rpartition",
    bytesSplitRule "split",
    bytesSplitRule "rsplit",
    methodRule .tbytes "splitlines" [keywordable "keepends" false]
      (fresh .list [(.elem, .bytes)])
      [("keepends", .truthValue)],
    methodRule .tbytes "zfill" [positional "width"] (.normal .bytes)
      [("width", index)],
    methodRule .tbytes "expandtabs" [keywordable "tabsize" false]
      (.normal .bytes) [("tabsize", index)],
    methodRule .tbytes "replace" [
        positional "old", positional "new", positional "count" false
      ] (.normal .bytes)
      [("old", bytesLike), ("new", bytesLike), ("count", index)],
    methodRule .tbytes "removeprefix" [positional "prefix"] (.normal .bytes)
      [("prefix", bytesLike)],
    methodRule .tbytes "removesuffix" [positional "suffix"] (.normal .bytes)
      [("suffix", bytesLike)],
    -- A str argument is a TypeError, which the contract reports.
    methodRule .tbytes "startswith" [
        positional "prefix", positional "start" false, positional "end" false
      ] (.normal .bool)
      [("prefix", .bytesLike false true), ("start", bound), ("end", bound)],
    methodRule .tbytes "endswith" [
        positional "suffix", positional "start" false, positional "end" false
      ] (.normal .bool)
      [("suffix", .bytesLike false true), ("start", bound), ("end", bound)],
    -- Decoding is the one that leaves the byte world, and it can fail on the
    -- bytes rather than on the arguments.
    methodRule .tbytes "decode" [
        keywordable "encoding" false, keywordable "errors" false
      ] (.alternatives [
          .normal .str,
          .raise (RaiseSpec.machine "UnicodeDecodeError"),
          .raise (RaiseSpec.machine "LookupError")
        ])
      [("encoding", str), ("errors", str)],
    methodRule .tbytes "join" [positional "iterable"]
      (normalOrRaise .bytes "TypeError") [("iterable", .materialized .any (lengthHint := false))],
    methodRule .tbytes "translate" [
        positional "table", keywordable "delete" false
      ] (.branch (.hasTag (.parameter "table") .tnone)
          (.normal .bytes)
          -- A table that isn't 256 bytes long raises ValueError.
          (normalOrRaise .bytes "ValueError"))
      [("table", .optional bytesLike), ("delete", bytesLike)],
    -- Static on the type, and both validate their input.
    methodRule .tbytes "fromhex" [positional "string"]
      (normalOrRaise .bytes "ValueError") [("string", .string)],
    methodRule .tbytes "maketrans" [positional "frm", positional "to"]
      (normalOrRaise .bytes "ValueError") [("frm", bytesLike), ("to", bytesLike)] ]

def lenRule : Rule :=
  functionRule "len" [positional "object"]
    (invokeBuiltin .builtinLen)
    [("object", .any)]

/-- With an encoding or errors, `str(b, "utf-8")` decodes `b`, which may fail like
    `bytes.decode`, and raises TypeError for an object that isn't bytes-like. -/
def strRule : Rule :=
  let decoding : Plan := .alternatives [
    .normal .str,
    .raise (RaiseSpec.machine "TypeError"),
    .raise (RaiseSpec.machine "UnicodeDecodeError"),
    .raise (RaiseSpec.machine "LookupError")
  ]
  functionRule "str"
    [keywordable "object" false, keywordable "encoding" false, keywordable "errors" false]
    (.branch (.supplied "encoding") decoding
      (.branch (.supplied "errors") decoding (invokeBuiltin .builtinStr)))
    [("object", .any), ("encoding", str), ("errors", str)]

def reprRule : Rule :=
  functionRule "repr" [positional "object"]
    (invokeBuiltin .builtinRepr) [("object", .any)]

def printRule : Rule :=
  functionRuleWith "print" {
      parameters := [
        keywordOnly "sep" false,
        keywordOnly "end" false,
        keywordOnly "file" false,
        keywordOnly "flush" false
      ]
      varPos := true
    }
    (.require (.withinDigitLimit .positionalArguments) (RaiseSpec.machine "ValueError") <|
      .require (.withinNestingLimit .positionalArguments) (RaiseSpec.machine "RecursionError") <|
      .normal .none)
    [("file", .invokesHook "write"), ("sep", optionalStr),
     ("end", optionalStr), ("flush", .truthValue)]

/-- `isinstance`'s checks of its class argument. A tuple must hold only classes, unions and such
tuples. CPython walks nested tuples recursively, so a deeply nested one raises RecursionError. -/
def isinstanceChecks : Plan :=
  .require (.onlyClasses (.elements (.parameter "classinfo"))) (RaiseSpec.machine "TypeError") <|
    .require (.withinNestingLimit (parameter "classinfo")) (RaiseSpec.machine "RecursionError")
    (.normal .bool)

def isinstanceRule : Rule :=
  functionRule "isinstance"
    [positional "object", positional "classinfo"]
    -- A value of unknown type may give any class as its `__class__`, which isinstance reads.
    (.branch (.hasTag (.parameter "object") .tany)
      (.obligate "dispatch-any" "isinstance reads the __class__ of an unknown value" isinstanceChecks)
      isinstanceChecks)
    [("object", .any), ("classinfo", .runtimeTags [.ttype, .tunion, .ttuple])]

def rangeRule : Rule :=
  functionRule "range" [
      positional "start",
      positional "stop" false,
      positional "step" false
    ] (.branch (.supplied "step")
        (.alternatives [
          fresh .range [(.elem, .int)],
          .raise (RaiseSpec.machine "ValueError")
        ])
        (fresh .range [(.elem, .int)]))
    [("start", index), ("stop", index), ("step", index)]

-- `iter`/`next` implement the protocol in their bodies, so their operands
-- carry no separate argument contract.
def iterRule : Rule :=
  functionRule "iter" [positional "iterable"]
    (invokeBuiltin .builtinIter)
    [("iterable", .any)]

def nextRule : Rule :=
  functionRule "next" [
      positional "iterator",
      positional "default" false
    ] (invokeBuiltin .builtinNext)
    [("iterator", .any), ("default", .any)]

def collectionConstructorRule (name : String) (cls : LocCls) : Rule :=
  functionRule name [positional "iterable" false]
    (.allocate cls [(.elem, .elements (.parameter "iterable"))] <|
      .branch (.definitelyNonempty (parameter "iterable"))
        (.mutate (.emptiness (.read (.local 0)) cls .nonempty)
          (.normal (.read (.local 0))))
        (.normal (.read (.local 0))))
    [("iterable", .materialized .iterable (lengthHint := true))]

def listRule : Rule := collectionConstructorRule "list" .list
def tupleRule : Rule := collectionConstructorRule "tuple" .tuple

def setRule : Rule :=
  functionRule "set" [positional "iterable" false]
    (.require (.hashable (.elements (.parameter "iterable")))
      (RaiseSpec.machine "TypeError") <|
      .require (.withinKeyNesting (.elements (.parameter "iterable")))
        (RaiseSpec.machine "RecursionError")
      (.allocate .set [(.elem, .elements (.parameter "iterable"))] <|
        .branch (.definitelyNonempty (parameter "iterable"))
          (.mutate (.emptiness (.read (.local 0)) .set .nonempty)
            (.normal (.read (.local 0))))
          (.normal (.read (.local 0)))))
    [("iterable", .iterable)]

/-- `dict(source)` is the destination the mapping-pairs contract populated;
    without a source it is a fresh empty dict. Keyword arguments are then stored under their
    names, as in `dict(a=2)`. -/
def dictRule : Rule :=
  functionRuleWith "dict" {
      parameters := [positional "mapping" false]
      varKw := true
    } (.branch (.supplied "mapping")
        (.mutate (.storeKeywords (.read (.parameter "mapping")))
          (.normal (.read (.parameter "mapping"))))
        (.allocate .dict [] <|
          .mutate (.storeKeywords (.read (.local 0)))
            (.normal (.read (.local 0)))))
    [("mapping", .mappingOrIterablePairs)]

def foundationRuleSet : RuleSet :=
  { rules := [
      listAppendRule,
      listClearRule,
      listCopyRule,
      listPopRule,
      setAddRule
    ] }

theorem foundationRuleSetCompiles :
    (compileRules foundationRuleSet).toOption.isSome = true := by
  native_decide

-- The theorem above proves this set validates; the table is built without
-- re-deriving that in every process.
def compiledFoundationRules : CompiledRules := buildTable foundationRuleSet

/-- `r`, whose signature is only one of the forms CPython accepts (`CallableRule.exactSignature`). -/
def narrower (r : Rule) : Rule :=
  { r with callable := { r.callable with exactSignature := false } }

def builtinRuleSet : RuleSet :=
  { rules :=
    [
      listAppendRule,
      listInsertRule,
      listExtendRule,
      listPopRule,
      listRemoveRule,
      listClearRule,
      listCopyRule,
      listCountRule,
      listIndexRule,
      listSortRule,
      listReverseRule,
      setAddRule,
      setDiscardRule,
      setRemoveRule,
      setPopRule,
      setClearRule,
      setCopyRule,
      setUnionRule,
      setIntersectionRule,
      setDifferenceRule,
      setSymmetricDifferenceRule,
      setUpdateRule,
      setDifferenceUpdateRule,
      setIntersectionUpdateRule,
      setSymmetricDifferenceUpdateRule,
      strEncodeRule,
      strFormatMapRule,
      strTranslateRule,
      genSendRule,
      narrower genThrowRule,
      setIsSubsetRule,
      setIsSupersetRule,
      setIsDisjointRule,
      tupleCountRule,
      tupleIndexRule,
      rangeCountRule,
      rangeIndexRule,
      dictGetRule,
      dictPopRule,
      dictKeysRule,
      dictValuesRule,
      dictItemsRule,
      dictSetdefaultRule,
      dictUpdateRule,
      dictCopyRule,
      dictFromkeysRule,
      dictClearRule,
      lenRule,
      narrower strRule,
      reprRule,
      printRule,
      isinstanceRule,
      rangeRule,
      narrower iterRule,
      nextRule,
      listRule,
      tupleRule,
      setRule,
      dictRule
    ] ++ stringRules ++ bytesRules ++ opaqueBuiltinMethodRules }

/-- The rule set compiles. Checked at build time, so an invalid rule can never
    degrade the engine to a smaller or empty rule database at run time. -/
theorem builtinRuleSetCompiles :
    (compileRules builtinRuleSet).toOption.isSome = true := by
  native_decide

def compiledBuiltinRules : CompiledRules := buildTable builtinRuleSet

/-- Every declared rule is present: a silently shrinking database is as bad as
    an empty one. -/
theorem builtinRulesComplete :
    compiledBuiltinRules.entries.length = builtinRuleSet.rules.length := by
  native_decide

def initialLiveRuleSet : RuleSet := builtinRuleSet

def compiledInitialLiveRules : CompiledRules := compiledBuiltinRules

end StrataPython.Admission.PyLateV0.RuleDriven
