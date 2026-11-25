/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Basic
public import StrataPython.Builtins
public import Std.Data.HashSet

/-! # The admission pass's allowlists and denylists

The pass rejects by default: a module, a member of a module, a builtin or a dunder is admitted
only if a list admits it: a list below, or the list of builtins and of CPython's modules
(`Admission/Builtins.lean`), whose functions and classes are `admittedBuiltins` and whose modules
are `admittedModules`. The allowlists hold what PyLate v0 models, and what
docs/PyHardInputRestrictions.md admits; PySpec specs admit more. The by-design lists are checked
first and win over the allowlists and the specs.
-/

namespace StrataPython.Admission

public section

/-! ## By design -/

/-- The by-design rule for a module, by the first segment of its dotted name. -/
def moduleDenied : String → Option Rule
  | "threading" | "_thread" | "multiprocessing" | "_multiprocessing" | "concurrent"
  | "signal" | "_signal" | "_xxsubinterpreters" => some .threadsSignals
  | "weakref" | "_weakref" | "_weakrefset" | "gc" | "atexit" => some .finalization
  | "ctypes" | "_ctypes" | "pickle" | "_pickle" | "marshal" | "mmap" | "shelve" | "copyreg"
  | "array" => some .rawMemory
  | "importlib" | "_frozen_importlib" | "_frozen_importlib_external" | "_imp" | "runpy"
  | "pkgutil" | "zipimport" => some .dynamicImport
  | "builtins" => some .builtinsModule
  | "inspect" | "traceback" => some .introspection
  -- CGEN-7 and CMPR-5: a model of `asyncio.gather` would need CMPR-5's analysis.
  | "asyncio" => some .coroutine
  | _ => none

/-- The members of `sys` that the pass admits, if a model of `sys` declares them. Each one reads a
fact about the interpreter and changes nothing:
- values that describe the interpreter and its platform, which no program can change: `version`,
  `version_info`, `hexversion`, `platform`, `byteorder`, `executable`, `maxsize`, `maxunicode`,
  `flags`, `float_info`, `int_info` and `hash_info`;
- `argv`, the command-line arguments, which CPython sets before the program runs;
- the functions that read a limit of CPython: `getrecursionlimit` and `get_int_max_str_digits`.
The members that a use could make run code or change a setting are left out, e.g. `path`, which
decides where later imports look, `implementation`, whose `cache_tag` decides whether imports
cache bytecode, `stdout`, whose `reconfigure` changes its encoding, `getsizeof`, which calls the
object's `__sizeof__`, and `intern`, which changes the table of interned strings. -/
def sysAdmittedMembers : List String :=
  ["argv", "version", "version_info", "hexversion", "platform", "byteorder", "executable",
    "maxsize", "maxunicode", "flags", "float_info", "int_info", "hash_info", "getrecursionlimit",
    "get_int_max_str_digits"]

/-- The members of `sys` that the pass also denies as a member of another module, which may
re-export them: those that reach frames or the module table, that set a limit of CPython, or that
install or are a hook that CPython calls, for monitoring, audit events, uncaught or unraisable
exceptions, or the perf profiler's trampoline. -/
def sysIntrospectionMembers : List String :=
  ["_getframe", "settrace", "setprofile", "_current_frames", "modules", "setrecursionlimit",
    "set_int_max_str_digits", "monitoring", "addaudithook", "excepthook", "unraisablehook",
    "activate_stack_trampoline"]

/-- Whether `path` is `sys` or a module below it, e.g. `sys.monitoring`. -/
def isSysModule (path : String) : Bool :=
  path == "sys" || path.startsWith "sys."

/-- The by-design rule for the member `name` of the module `path`, which only a reference to a
module's member gets: every member of `sys` that `sysAdmittedMembers` doesn't hold, also one that
a model of `sys` declares, every member of a module below `sys`, and a name that
`sysIntrospectionMembers` lists, of any other module. On a receiver that isn't a module, such a
name is an ordinary attribute. -/
def moduleMemberDenied (path name : String) : Option Rule :=
  if isSysModule path then
    if path == "sys" && sysAdmittedMembers.contains name then none else some .introspection
  else if sysIntrospectionMembers.contains name then some .introspection
  else none

/-- The members of `json` that the pass admits, if a model of `json` declares them: `loads`, `dumps`
and `JSONDecodeError`. -/
def jsonAdmittedMembers : List String := ["loads", "dumps", "JSONDecodeError"]

/-- The members that the pass admits of a CPython module that a model declares, for a module with
such a list. `check` drops the model's other declarations before it builds the model table, so no
rule can admit them, and no table needs a flag that tells a CPython module from a library.
`moduleMemberDenied` also rejects those members of `sys`, with its own message. `check` drops the
model of every other CPython module (`readsModelOf`), e.g. `timeit`, `os` or `typing`, so the pass
treats that module as one without a model. -/
def stdlibSpecMembers? : String → Option (List String)
  | "sys" => some sysAdmittedMembers
  | "json" => some jsonAdmittedMembers
  | _ => none

/-- What a rejection by `moduleMemberDenied` adds to its message: for a member of `sys` or of a
module below it, that the pass doesn't admit it. -/
def moduleMemberDeniedNote (path : String) : String :=
  if isSysModule path then s!", a member of {path} that the pass doesn't admit" else ""

/-- The by-design rule for a member of a module, whatever the module: the name names a denied
module (many modules re-export them, e.g. `logging.threading`), or a member that builds code or
classes. `signal` and `gc` are left out: they are also common names of other things. -/
def memberDenied : String → Option Rule
  | "FunctionType" | "LambdaType" | "CodeType" | "new_class" => some .dynamicCode
  | "__builtins__" => some .builtinsModule
  | "signal" | "gc" => none
  | name => moduleDenied name

/-- The by-design rule for a builtin name. -/
def builtinDenied : String → Option Rule
  | "eval" | "exec" | "compile" | "globals" | "locals" | "vars" | "breakpoint"
  | "__build_class__" => some .dynamicCode
  | "__import__" => some .dynamicImport
  | "memoryview" | "bytearray" => some .rawMemory
  | "__builtins__" => some .builtinsModule
  | "__loader__" | "__spec__" => some .dynamicImport
  | _ => none

/-- The by-design rule for a dunder attribute, on any receiver. -/
def dunderAttrDenied : String → Option Rule
  | "__code__" | "__defaults__" | "__kwdefaults__" | "__closure__" | "__globals__" =>
    some .dynamicCode
  | "__builtins__" => some .builtinsModule
  | "__loader__" | "__spec__" => some .dynamicImport
  | "__traceback__" | "__self__" => some .introspection
  -- REFL-2: an object's namespace as a value.
  | "__dict__" => some .rigidShapes
  | "__buffer__" | "__release_buffer__" => some .rawMemory
  | _ => none

/-- Frame, traceback and code attributes, rejected by design on any receiver: they reach the
builtins, as `(x for x in [1]).gi_frame.f_builtins` does. -/
def frameAttrs : List String :=
  ["gi_frame", "gi_code", "cr_frame", "cr_code", "ag_frame", "ag_code", "tb_frame", "tb_next",
   "f_back", "f_globals", "f_locals", "f_builtins", "f_code"]

/-! ## Allowlists -/

/-- The builtin exception classes that PyLate v0 models
(`StrataPython/Admission/PyLateV0/Syntax/ClassTable.lean`). -/
def builtinExceptions : List String :=
  ["BaseException", "Exception", "SystemExit", "KeyboardInterrupt", "GeneratorExit",
   "ArithmeticError", "ZeroDivisionError", "OverflowError", "FloatingPointError",
   "AssertionError", "AttributeError", "LookupError", "IndexError", "KeyError", "NameError",
   "UnboundLocalError", "RuntimeError", "NotImplementedError", "RecursionError",
   "StopIteration", "StopAsyncIteration", "TypeError", "ValueError", "UnicodeError",
   "UnicodeEncodeError", "UnicodeDecodeError", "OSError", "FileNotFoundError", "EOFError",
   "MemoryError", "SystemError"]

/-- The base of each exception class of `builtinExceptions` other than `BaseException`, and of
`FrozenInstanceError` (`dataclasses.FrozenInstanceError`), in CPython 3.12. -/
def exceptionParent : String → Option String
  | "Exception" | "SystemExit" | "KeyboardInterrupt" | "GeneratorExit" => some "BaseException"
  | "ZeroDivisionError" | "OverflowError" | "FloatingPointError" => some "ArithmeticError"
  | "IndexError" | "KeyError" => some "LookupError"
  | "UnboundLocalError" => some "NameError"
  | "NotImplementedError" | "RecursionError" => some "RuntimeError"
  | "UnicodeError" => some "ValueError"
  | "UnicodeEncodeError" | "UnicodeDecodeError" => some "UnicodeError"
  | "FileNotFoundError" => some "OSError"
  | "FrozenInstanceError" => some "AttributeError"
  | "ArithmeticError" | "AssertionError" | "AttributeError" | "LookupError" | "NameError"
  | "RuntimeError" | "StopIteration" | "StopAsyncIteration" | "TypeError" | "ValueError"
  | "OSError" | "EOFError" | "MemoryError" | "SystemError" => some "Exception"
  | _ => none

/-- The solid base of each exception class of `exceptionParent` and of `BaseException`: the
class whose instance layout its own is, as CPython 3.12's `solid_base` gives it. These classes
add fields to their base's layout: `SystemExit`, `AttributeError`, `NameError`, `StopIteration`,
`UnicodeEncodeError`, `UnicodeDecodeError` and `OSError`. Every other one has its base's layout,
so `BaseException`'s, but `UnboundLocalError` has `NameError`'s, `FileNotFoundError` `OSError`'s,
and `FrozenInstanceError` `AttributeError`'s. -/
def exceptionSolidBase (e : String) : String :=
  if ["SystemExit", "AttributeError", "NameError", "StopIteration", "UnicodeEncodeError",
      "UnicodeDecodeError", "OSError"].contains e then e
  else match e with
    | "UnboundLocalError" => "NameError"
    | "FileNotFoundError" => "OSError"
    | "FrozenInstanceError" => "AttributeError"
    | _ => "BaseException"

/-- `StrataPython.cpythonBuiltins` as a set. A load of one of these is checked as a reference to
the builtin, whatever the module binds. -/
def allBuiltinsSet : Std.HashSet String := StrataPython.cpythonBuiltins.foldl (·.insert ·) {}

/-- The top-level names of CPython 3.12's own modules, which a program module of the same name
hides: `sys.stdlib_module_names`; the frozen modules (`_imp._frozen_module_names()`), e.g.
`__hello__`; `sitecustomize` and `usercustomize`, which `site` imports at start-up; and
`sys.builtin_module_names` of the CPython 3.12.15 build that the tests use, e.g. `xxsubtype`,
which another build may lack. A test of the admission pass checks that the list holds every such
name of the CPython that runs it. -/
def cpythonModules : List String :=
  ["__future__", "__hello__", "__hello_alias__", "__hello_only__", "__phello__", "__phello_alias__",
   "_abc", "_aix_support", "_ast", "_asyncio", "_bisect", "_blake2", "_bz2", "_codecs",
   "_codecs_cn", "_codecs_hk", "_codecs_iso2022", "_codecs_jp", "_codecs_kr", "_codecs_tw",
   "_collections", "_collections_abc", "_compat_pickle", "_compression", "_contextvars", "_crypt",
   "_csv", "_ctypes", "_curses", "_curses_panel", "_datetime", "_dbm", "_decimal", "_elementtree",
   "_frozen_importlib", "_frozen_importlib_external", "_functools", "_gdbm", "_hashlib", "_heapq",
   "_imp", "_io", "_json", "_locale", "_lsprof", "_lzma", "_markupbase", "_md5", "_msi",
   "_multibytecodec", "_multiprocessing", "_opcode", "_operator", "_osx_support", "_overlapped",
   "_pickle", "_posixshmem", "_posixsubprocess", "_py_abc", "_pydatetime", "_pydecimal", "_pyio",
   "_pylong", "_queue", "_random", "_scproxy", "_sha1", "_sha2", "_sha3", "_signal",
   "_sitebuiltins", "_socket", "_sqlite3", "_sre", "_ssl", "_stat", "_statistics", "_string",
   "_strptime", "_struct", "_symtable", "_thread", "_threading_local", "_tkinter", "_tokenize",
   "_tracemalloc", "_typing", "_uuid", "_warnings", "_weakref", "_weakrefset", "_winapi", "_wmi",
   "_xxinterpchannels", "_xxsubinterpreters", "_zoneinfo", "abc", "aifc", "antigravity", "argparse",
   "array", "ast", "asyncio", "atexit", "audioop", "base64", "bdb", "binascii", "bisect",
   "builtins", "bz2", "cProfile", "calendar", "cgi", "cgitb", "chunk", "cmath", "cmd", "code",
   "codecs", "codeop", "collections", "colorsys", "compileall", "concurrent", "configparser",
   "contextlib", "contextvars", "copy", "copyreg", "crypt", "csv", "ctypes", "curses",
   "dataclasses", "datetime", "dbm", "decimal", "difflib", "dis", "doctest", "email", "encodings",
   "ensurepip", "enum", "errno", "faulthandler", "fcntl", "filecmp", "fileinput", "fnmatch",
   "fractions", "ftplib", "functools", "gc", "genericpath", "getopt", "getpass", "gettext", "glob",
   "graphlib", "grp", "gzip", "hashlib", "heapq", "hmac", "html", "http", "idlelib", "imaplib",
   "imghdr", "importlib", "inspect", "io", "ipaddress", "itertools", "json", "keyword", "lib2to3",
   "linecache", "locale", "logging", "lzma", "mailbox", "mailcap", "marshal", "math", "mimetypes",
   "mmap", "modulefinder", "msilib", "msvcrt", "multiprocessing", "netrc", "nis", "nntplib", "nt",
   "ntpath", "nturl2path", "numbers", "opcode", "operator", "optparse", "os", "ossaudiodev",
   "pathlib", "pdb", "pickle", "pickletools", "pipes", "pkgutil", "platform", "plistlib", "poplib",
   "posix", "posixpath", "pprint", "profile", "pstats", "pty", "pwd", "py_compile", "pyclbr",
   "pydoc", "pydoc_data", "pyexpat", "queue", "quopri", "random", "re", "readline", "reprlib",
   "resource", "rlcompleter", "runpy", "sched", "secrets", "select", "selectors", "shelve", "shlex",
   "shutil", "signal", "site", "sitecustomize", "smtplib", "sndhdr", "socket", "socketserver",
   "spwd", "sqlite3", "sre_compile", "sre_constants", "sre_parse", "ssl", "stat", "statistics",
   "string", "stringprep", "struct", "subprocess", "sunau", "symtable", "sys", "sysconfig",
   "syslog", "tabnanny", "tarfile", "telnetlib", "tempfile", "termios", "textwrap", "this",
   "threading", "time", "timeit", "tkinter", "token", "tokenize", "tomllib", "trace", "traceback",
   "tracemalloc", "tty", "turtle", "turtledemo", "types", "typing", "unicodedata", "unittest",
   "urllib", "usercustomize", "uu", "uuid", "venv", "warnings", "wave", "weakref", "webbrowser",
   "winreg", "winsound", "wsgiref", "xdrlib", "xml", "xmlrpc", "xxsubtype", "zipapp", "zipfile",
   "zipimport", "zlib", "zoneinfo"]

/-- `cpythonModules` as a set. -/
def cpythonModulesSet : Std.HashSet String := cpythonModules.foldl (·.insert ·) {}

/-- Whether `check` reads the PySpec specs of the module `m`. It reads those of a module outside
CPython, and those of `sys` and `json`, whose lists of admitted members (`stdlibSpecMembers?`)
bound what a spec admits. A spec of another CPython module could admit a member that no rule
checks, e.g. `timeit.timeit`, which runs the code in a string. -/
def readsModelOf (m : String) : Bool :=
  (stdlibSpecMembers? m).isSome || !cpythonModulesSet.contains (topModule m)

/-- The lazy builtins of §5's D1.5 in docs/PyHardInputRestrictions.md, whose iterators CMPR-4
lets only a `for`, a comprehension or an eager builtin consume, once. -/
def lazyBuiltins : List String := ["zip", "enumerate", "map", "filter", "reversed"]

/-- CMPR-4's eager builtins, whose sole argument may be a generator expression. -/
def eagerBuiltins : List String :=
  ["list", "tuple", "set", "dict", "sum", "min", "max", "sorted", "any", "all"]

/-- The builtins that docs/PyHardInputRestrictions.md admits, each with the row that names it:
the lazy builtins and `frozenset` of §5's D1.5 (and `bytearray`, which `raw-memory` rejects by
design), CMPR-4's eager builtins, CGEN-1's one-argument `type`, CGEN-5's decorators, SHAPE-8's
`super`, REFL-1's attribute builtins, and EQHS-2's `id` and `print`.
`StrataPythonTestExtra/AdmissionDocsTest.lean` checks that each row names its builtins. -/
def restrictionBuiltins : List (String × String) :=
  ((["frozenset", "bytearray"] ++ lazyBuiltins).map (·, "D1.5")) ++
  (eagerBuiltins.map (·, "CMPR-4")) ++
  [("type", "CGEN-1"), ("property", "CGEN-5"), ("classmethod", "CGEN-5"),
   ("staticmethod", "CGEN-5"), ("super", "SHAPE-8")] ++
  (attrBuiltins.map (·, "REFL-1")) ++ [("id", "EQHS-2"), ("print", "EQHS-2")]

/-- The builtins that PyLate v0's reader gives builtin semantics (`reservedNames` in
`StrataPython/Admission/PyLateV0/Syntax/Check.lean`). PyLate v0 models `int`, `float`, `bool`,
`complex` and `object` only in annotations and as the second argument of `isinstance`: its
reader refuses any other use of them (`unmodeled-scalar-constructor`), so PyLate v0 gives a
module that uses one at run time no hints. -/
def pyLateBuiltins : List String :=
  ["len", "range", "print", "isinstance", "next", "iter", "list", "dict", "set", "tuple", "str",
   "int", "bool", "float", "complex", "object"] ++ builtinExceptions

/-! ## Dunders -/

/-- The dunder methods a class body may define: those that PyLate v0 dispatches. `__eq__`,
`__ne__` and `__hash__` are not on it ("not yet", `user-equality`); `__del__`,
`__instancecheck__` and `__subclasscheck__` are rejected by design. -/
def admittedDunderMethods : List String :=
  ["__init__", "__repr__", "__str__", "__format__", "__bool__", "__len__", "__iter__",
   "__enter__", "__exit__",
   "__next__", "__contains__", "__getitem__", "__setitem__", "__call__", "__index__", "__int__",
   "__float__", "__neg__", "__pos__", "__invert__", "__lt__", "__le__", "__gt__", "__ge__"] ++
  (["add", "sub", "mul", "truediv", "floordiv", "mod", "pow", "lshift", "rshift", "and", "xor",
    "or"].flatMap fun op => [s!"__{op}__", s!"__r{op}__"])

/-- Dunder names a class body may bind as data: those that PyLate v0 models. -/
def admittedDunderData : List String := ["__slots__"]

/-- The names of `object`, as CPython 3.12's `dir(object)` gives them. -/
def objectAttrs : List String :=
  ["__class__", "__delattr__", "__dir__", "__doc__", "__eq__", "__format__", "__ge__",
    "__getattribute__", "__getstate__", "__gt__", "__hash__", "__init__", "__init_subclass__",
    "__le__", "__lt__", "__ne__", "__new__", "__reduce__", "__reduce_ex__", "__repr__",
    "__setattr__", "__sizeof__", "__str__", "__subclasshook__"]

/-- The names that each builtin collection that may be a base has besides those of `object`, as
CPython 3.12's `dir()` gives them (`collectionAttrs`). A subclass may define none of them, nor any
of `object`'s (`checkClasses`). -/
def collectionOwnAttrs : List (String × List String) := [
  ("dict",
    ["__class_getitem__", "__contains__", "__delitem__", "__getitem__", "__ior__", "__iter__",
      "__len__", "__or__", "__reversed__", "__ror__", "__setitem__", "clear", "copy", "fromkeys",
      "get", "items", "keys", "pop", "popitem", "setdefault", "update", "values"]),
  ("list",
    ["__add__", "__class_getitem__", "__contains__", "__delitem__", "__getitem__", "__iadd__",
      "__imul__", "__iter__", "__len__", "__mul__", "__reversed__", "__rmul__", "__setitem__",
      "append", "clear", "copy", "count", "extend", "index", "insert", "pop", "remove", "reverse",
      "sort"]),
  ("set",
    ["__and__", "__class_getitem__", "__contains__", "__iand__", "__ior__", "__isub__", "__iter__",
      "__ixor__", "__len__", "__or__", "__rand__", "__ror__", "__rsub__", "__rxor__", "__sub__",
      "__xor__", "add", "clear", "copy", "difference", "difference_update", "discard",
      "intersection", "intersection_update", "isdisjoint", "issubset", "issuperset", "pop",
      "remove", "symmetric_difference", "symmetric_difference_update", "union", "update"]),
  ("frozenset",
    ["__and__", "__class_getitem__", "__contains__", "__iter__", "__len__", "__or__", "__rand__",
      "__ror__", "__rsub__", "__rxor__", "__sub__", "__xor__", "copy", "difference", "intersection",
      "isdisjoint", "issubset", "issuperset", "symmetric_difference", "union"]),
  ("tuple",
    ["__add__", "__class_getitem__", "__contains__", "__getitem__", "__getnewargs__", "__iter__",
      "__len__", "__mul__", "__rmul__", "count", "index"]),
  ("str",
    ["__add__", "__contains__", "__getitem__", "__getnewargs__", "__iter__", "__len__", "__mod__",
      "__mul__", "__rmod__", "__rmul__", "capitalize", "casefold", "center", "count", "encode",
      "endswith", "expandtabs", "find", "format", "format_map", "index", "isalnum", "isalpha",
      "isascii", "isdecimal", "isdigit", "isidentifier", "islower", "isnumeric", "isprintable",
      "isspace", "istitle", "isupper", "join", "ljust", "lower", "lstrip", "maketrans", "partition",
      "removeprefix", "removesuffix", "replace", "rfind", "rindex", "rjust", "rpartition", "rsplit",
      "rstrip", "split", "splitlines", "startswith", "strip", "swapcase", "title", "translate",
      "upper", "zfill"]),
  ("bytes",
    ["__add__", "__buffer__", "__bytes__", "__contains__", "__getitem__", "__getnewargs__",
      "__iter__", "__len__", "__mod__", "__mul__", "__rmod__", "__rmul__", "capitalize", "center",
      "count", "decode", "endswith", "expandtabs", "find", "fromhex", "hex", "index", "isalnum",
      "isalpha", "isascii", "isdigit", "islower", "isspace", "istitle", "isupper", "join", "ljust",
      "lower", "lstrip", "maketrans", "partition", "removeprefix", "removesuffix", "replace",
      "rfind", "rindex", "rjust", "rpartition", "rsplit", "rstrip", "split", "splitlines",
      "startswith", "strip", "swapcase", "title", "translate", "upper", "zfill"]),
  ("bytearray",
    ["__add__", "__alloc__", "__buffer__", "__contains__", "__delitem__", "__getitem__", "__iadd__",
      "__imul__", "__iter__", "__len__", "__mod__", "__mul__", "__release_buffer__", "__rmod__",
      "__rmul__", "__setitem__", "append", "capitalize", "center", "clear", "copy", "count",
      "decode", "endswith", "expandtabs", "extend", "find", "fromhex", "hex", "index", "insert",
      "isalnum", "isalpha", "isascii", "isdigit", "islower", "isspace", "istitle", "isupper",
      "join", "ljust", "lower", "lstrip", "maketrans", "partition", "pop", "remove", "removeprefix",
      "removesuffix", "replace", "reverse", "rfind", "rindex", "rjust", "rpartition", "rsplit",
      "rstrip", "split", "splitlines", "startswith", "strip", "swapcase", "title", "translate",
      "upper", "zfill"]),
  ("collections.OrderedDict",
    ["__class_getitem__", "__contains__", "__delitem__", "__dict__", "__getitem__", "__ior__",
      "__iter__", "__len__", "__or__", "__reversed__", "__ror__", "__setitem__", "clear", "copy",
      "fromkeys", "get", "items", "keys", "move_to_end", "pop", "popitem", "setdefault", "update",
      "values"]),
  ("collections.defaultdict",
    ["__class_getitem__", "__contains__", "__copy__", "__delitem__", "__getitem__", "__ior__",
      "__iter__", "__len__", "__missing__", "__module__", "__or__", "__reversed__", "__ror__",
      "__setitem__", "clear", "copy", "default_factory", "fromkeys", "get", "items", "keys", "pop",
      "popitem", "setdefault", "update", "values"]),
  ("collections.Counter",
    ["__add__", "__and__", "__class_getitem__", "__contains__", "__delitem__", "__dict__",
      "__getitem__", "__iadd__", "__iand__", "__ior__", "__isub__", "__iter__", "__len__",
      "__missing__", "__module__", "__neg__", "__or__", "__pos__", "__reversed__", "__ror__",
      "__setitem__", "__sub__", "__weakref__", "_keep_positive", "clear", "copy", "elements",
      "fromkeys", "get", "items", "keys", "most_common", "pop", "popitem", "setdefault", "subtract",
      "total", "update", "values"]),
  ("collections.deque",
    ["__add__", "__class_getitem__", "__contains__", "__copy__", "__delitem__", "__getitem__",
      "__iadd__", "__imul__", "__iter__", "__len__", "__module__", "__mul__", "__reversed__",
      "__rmul__", "__setitem__", "append", "appendleft", "clear", "copy", "count", "extend",
      "extendleft", "index", "insert", "maxlen", "pop", "popleft", "remove", "reverse", "rotate"])
]

/-- The names that a builtin collection's C code calls on a subclass that defines them, although
the collection itself doesn't have them: `dict.__getitem__` calls `__missing__`. A subclass may
not define these either (`checkClasses`). -/
def collectionHooks : List String := ["__missing__"]

/-- The names that the builtin collection `c` of `collectionOwnAttrs` has, `object`'s included. -/
def collectionAttrs (c : String) : List String :=
  objectAttrs ++ ((collectionOwnAttrs.lookup c).getD [])

/-- Dunder attributes that may be read, besides the admitted dunder methods: those that PyLate v0
models. The class rules admit `__mro__` only on a program class (`checkShapes`). -/
def readableDunderAttrs : List String := ["__mro__"]

/-- Dunder names a module may bind. A module-level `__getattr__` or `__dir__` is rejected by
design (PEP 562 makes `from m import x` call it). -/
def admittedModuleDunders : List String := ["__all__"]

end

end StrataPython.Admission
