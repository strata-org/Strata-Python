/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The core semantic parameter tables (REQUIREMENTS.md section 2):
dir()-derived method ground truth per builtin type (the three-way
policy's 'known' set) and the modeled builtin callables.
-/
module

public import StrataPython.Admission.PyLateV0.Domains.Value

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- Every non-dunder method the builtin type really has (dir()-derived,
    CPython 3.12). A call outside this list and `builtinDunders` is a true AttributeError; a
    call inside it that the table below does not model is an opaque call:
    result any, receiver edges havocked, obligation emitted. -/
def knownMethods : Tag → List String
  | .tlist => ["append", "clear", "copy", "count", "extend", "index",
               "insert", "pop", "remove", "reverse", "sort"]
  | .tdict => ["clear", "copy", "fromkeys", "get", "items", "keys", "pop",
               "popitem", "setdefault", "update", "values"]
  | .tdictkeys | .tdictitems | .tdictvalues => []
  | .tset => ["add", "clear", "copy", "difference", "difference_update",
              "discard", "intersection", "intersection_update",
              "isdisjoint", "issubset", "issuperset", "pop", "remove",
              "symmetric_difference", "symmetric_difference_update",
              "union", "update"]
  | .tbool => ["as_integer_ratio", "bit_count", "bit_length", "conjugate", "from_bytes",
              "is_integer", "to_bytes"]
  | .tint => ["as_integer_ratio", "bit_count", "bit_length", "conjugate", "from_bytes",
              "is_integer", "to_bytes"]
  | .tfloat => ["as_integer_ratio", "conjugate", "fromhex", "hex", "is_integer"]
  | .tcomplex => ["conjugate"]
  | .ttuple => ["count", "index"]
  | .trange => ["count", "index"]
  | .tgen => ["close", "send", "throw"]
  | .tstr => ["capitalize", "casefold", "center", "count", "encode",
              "endswith", "expandtabs", "find", "format", "format_map",
              "index", "isalnum", "isalpha", "isascii", "isdecimal",
              "isdigit", "isidentifier", "islower", "isnumeric",
              "isprintable", "isspace", "istitle", "isupper", "join",
              "ljust", "lower", "lstrip", "maketrans", "partition",
              "removeprefix", "removesuffix", "replace", "rfind",
              "rindex", "rjust", "rpartition", "rsplit", "rstrip",
              "split", "splitlines", "startswith", "strip", "swapcase",
              "title", "translate", "upper", "zfill"]
  -- The bytes surface is real but unmodeled: listing it here routes an
  -- unmodeled call through the widening path instead of claiming
  -- AttributeError, which would delete a completion CPython performs.
  | .tbytes => ["capitalize", "center", "count", "decode", "endswith",
                "expandtabs", "find", "fromhex", "hex", "index", "isalnum", "isalpha",
                "isascii", "isdigit", "islower", "isspace", "istitle",
                "isupper", "join", "ljust", "lower", "lstrip", "maketrans", "partition",
                "removeprefix", "removesuffix", "replace", "rfind", "rindex",
                "rjust", "rpartition", "rsplit", "rstrip", "split",
                "splitlines", "startswith", "strip", "swapcase", "title",
                "translate", "upper", "zfill"]
  | _ => []

/-- The dunder attributes of `object`, which every value has (CPython 3.12 `dir(object)`). -/
def objectDunders : List String := [
  "__class__", "__delattr__", "__dir__", "__doc__", "__eq__", "__format__", "__ge__",
  "__getattribute__", "__getstate__", "__gt__", "__hash__", "__init__", "__init_subclass__",
  "__le__", "__lt__", "__ne__", "__new__", "__reduce__", "__reduce_ex__", "__repr__",
  "__setattr__", "__sizeof__", "__str__", "__subclasshook__"]

/-- Every dunder attribute a builtin value has: `objectDunders` plus its type's own
(CPython 3.12 `dir`). A dunder outside this list is a true AttributeError. -/
def builtinDunders (tag : Tag) : List String :=
  objectDunders ++ match tag with
  | .tnone | .tnotimpl =>
    ["__bool__"]
  | .tbool | .tint =>
    ["__abs__", "__add__", "__and__", "__bool__", "__ceil__", "__divmod__", "__float__",
    "__floor__", "__floordiv__", "__getnewargs__", "__index__", "__int__", "__invert__",
    "__lshift__", "__mod__", "__mul__", "__neg__", "__or__", "__pos__", "__pow__", "__radd__",
    "__rand__", "__rdivmod__", "__rfloordiv__", "__rlshift__", "__rmod__", "__rmul__",
    "__ror__", "__round__", "__rpow__", "__rrshift__", "__rshift__", "__rsub__", "__rtruediv__",
    "__rxor__", "__sub__", "__truediv__", "__trunc__", "__xor__"]
  | .tfloat =>
    ["__abs__", "__add__", "__bool__", "__ceil__", "__divmod__", "__float__", "__floor__",
    "__floordiv__", "__getformat__", "__getnewargs__", "__int__", "__mod__", "__mul__",
    "__neg__", "__pos__", "__pow__", "__radd__", "__rdivmod__", "__rfloordiv__", "__rmod__",
    "__rmul__", "__round__", "__rpow__", "__rsub__", "__rtruediv__", "__sub__", "__truediv__",
    "__trunc__"]
  | .tcomplex =>
    ["__abs__", "__add__", "__bool__", "__complex__", "__getnewargs__", "__mul__", "__neg__",
    "__pos__", "__pow__", "__radd__", "__rmul__", "__rpow__", "__rsub__", "__rtruediv__",
    "__sub__", "__truediv__"]
  | .tstr =>
    ["__add__", "__contains__", "__getitem__", "__getnewargs__", "__iter__", "__len__",
    "__mod__", "__mul__", "__rmod__", "__rmul__"]
  | .tbytes =>
    ["__add__", "__buffer__", "__bytes__", "__contains__", "__getitem__", "__getnewargs__",
    "__iter__", "__len__", "__mod__", "__mul__", "__rmod__", "__rmul__"]
  | .tlist =>
    ["__add__", "__class_getitem__", "__contains__", "__delitem__", "__getitem__", "__iadd__",
    "__imul__", "__iter__", "__len__", "__mul__", "__reversed__", "__rmul__", "__setitem__"]
  | .tdict =>
    ["__class_getitem__", "__contains__", "__delitem__", "__getitem__", "__ior__", "__iter__",
    "__len__", "__or__", "__reversed__", "__ror__", "__setitem__"]
  | .tset =>
    ["__and__", "__class_getitem__", "__contains__", "__iand__", "__ior__", "__isub__",
    "__iter__", "__ixor__", "__len__", "__or__", "__rand__", "__ror__", "__rsub__", "__rxor__",
    "__sub__", "__xor__"]
  | .ttuple =>
    ["__add__", "__class_getitem__", "__contains__", "__getitem__", "__getnewargs__", "__iter__",
    "__len__", "__mul__", "__rmul__"]
  | .trange =>
    ["__bool__", "__contains__", "__getitem__", "__iter__", "__len__", "__reversed__"]
  | .tgen =>
    ["__del__", "__iter__", "__name__", "__next__", "__qualname__"]
  | _ => []

/-- The dunder attributes an instance of a user class has, of those a program may name: those of
`objectDunders`, and `__module__`. The reader refuses the others (`nameableDunders`). -/
def userObjectDunders : List String := objectDunders ++ ["__module__"]

/-- The attributes an instance of a builtin exception class has, other than dunders and those of
`object` (CPython 3.12 `dir`). An instance of a user exception class has those of the builtin
classes in its MRO. `OSError.characters_written` raises AttributeError until it is set. -/
def exceptionAttrsOf (cls : String) : List String :=
  ["add_note", "args", "with_traceback"] ++ match cls with
  | "SystemExit" => ["code"]
  | "AttributeError" => ["name", "obj"]
  | "NameError" | "UnboundLocalError" => ["name"]
  | "StopIteration" => ["value"]
  | "UnicodeEncodeError" | "UnicodeDecodeError" =>
    ["encoding", "end", "object", "reason", "start"]
  | "OSError" | "FileNotFoundError" =>
    ["characters_written", "errno", "filename", "filename2", "strerror"]
  | _ => []

/-- The methods that may remove keys or elements. A call of one marks the receiver's iterators
(`AState.markKeysChanged`), whether or not its transfer changes the state. Additions need no
entry: the heap write that adds a key marks them. -/
def removesKeys : Tag → String → Bool
  | .tdict, m => ["pop", "popitem", "clear"].contains m
  | .tset, m => ["remove", "discard", "pop", "clear", "difference_update",
                 "intersection_update", "symmetric_difference_update"].contains m
  | _, _ => false

def builtinFuncs : List String :=
  ["len", "range", "print", "isinstance", "next", "iter", "str", "repr",
   "list", "dict", "set", "tuple"]

def builtinTypeNames : List String :=
  ["object", "type", "bool", "int", "float", "complex", "str", "list",
   "dict", "set", "tuple", "range"]

/-- The tag of a builtin type's instances, by the type's name, e.g. `str`: the tag whose
`Tag.render` is that name. -/
def builtinTypeTag? (n : String) : Option Tag :=
  [Tag.tbool, .tint, .tfloat, .tcomplex, .tstr, .tlist, .tdict, .tset, .ttuple, .trange].find?
    (·.render == n)

/-- The class and static methods of a builtin type, other than dunders (CPython 3.12). A call
through the type takes no instance first. -/
def builtinClassMethods : Tag → List String
  | .tdict => ["fromkeys"]
  | .tint | .tbool => ["from_bytes"]
  | .tfloat => ["fromhex"]
  | .tstr => ["maketrans"]
  | .tbytes => ["fromhex", "maketrans"]
  | _ => []

-- ------------------------------------------------------------------ logs

end StrataPython.Admission.PyLateV0
