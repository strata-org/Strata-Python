/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # CPython 3.12's attributes of the types that the member rules consider

`StrataPythonTest/Admission/cpython_inventory.py` prints these tables from CPython 3.12, and
`AdmissionTest` checks that `inventoryLines` prints the same lines. To change the table, run the
script and rewrite `cpythonInventory` from its output.
-/

namespace StrataPython.Admission

public section

/-- For each type that the member rules consider, by its key (a builtin type's `__name__`, or
`module.qualname` for another type), its non-dunder attributes, grouped by the class of its MRO
that owns each one: the class whose `vars()` holds it, or the type itself for an attribute that its
instances hold in their `__dict__`. Each group is the owner and its names, separated by spaces. -/
def cpythonInventory : List (String × List (String × String)) := [
  ("ArithmeticError", [("BaseException", "add_note args with_traceback")]),
  ("AssertionError", [("BaseException", "add_note args with_traceback")]),
  ("AttributeError", [
    ("AttributeError", "name obj"),
    ("BaseException", "add_note args with_traceback")]),
  ("BaseException", [("BaseException", "add_note args with_traceback")]),
  ("BlockingIOError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("BrokenPipeError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("BufferError", [("BaseException", "add_note args with_traceback")]),
  ("BytesWarning", [("BaseException", "add_note args with_traceback")]),
  ("ChildProcessError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("ConnectionAbortedError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("ConnectionError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("ConnectionRefusedError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("ConnectionResetError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("DeprecationWarning", [("BaseException", "add_note args with_traceback")]),
  ("EOFError", [("BaseException", "add_note args with_traceback")]),
  ("EncodingWarning", [("BaseException", "add_note args with_traceback")]),
  ("Exception", [("BaseException", "add_note args with_traceback")]),
  ("FileExistsError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("FileNotFoundError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("FloatingPointError", [("BaseException", "add_note args with_traceback")]),
  ("FutureWarning", [("BaseException", "add_note args with_traceback")]),
  ("GeneratorExit", [("BaseException", "add_note args with_traceback")]),
  ("ImportError", [
    ("ImportError", "msg name name_from path"),
    ("BaseException", "add_note args with_traceback")]),
  ("ImportWarning", [("BaseException", "add_note args with_traceback")]),
  ("IndentationError", [
    ("SyntaxError", "end_lineno end_offset filename lineno msg offset print_file_and_line " ++
      "text"),
    ("BaseException", "add_note args with_traceback")]),
  ("IndexError", [("BaseException", "add_note args with_traceback")]),
  ("InterruptedError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("IsADirectoryError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("KeyError", [("BaseException", "add_note args with_traceback")]),
  ("KeyboardInterrupt", [("BaseException", "add_note args with_traceback")]),
  ("LookupError", [("BaseException", "add_note args with_traceback")]),
  ("MemoryError", [("BaseException", "add_note args with_traceback")]),
  ("ModuleNotFoundError", [
    ("ImportError", "msg name name_from path"),
    ("BaseException", "add_note args with_traceback")]),
  ("NameError", [("NameError", "name"), ("BaseException", "add_note args with_traceback")]),
  ("NoneType", []),
  ("NotADirectoryError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("NotImplementedError", [("BaseException", "add_note args with_traceback")]),
  ("NotImplementedType", []),
  ("OSError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("OverflowError", [("BaseException", "add_note args with_traceback")]),
  ("PendingDeprecationWarning", [("BaseException", "add_note args with_traceback")]),
  ("PermissionError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("ProcessLookupError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("RecursionError", [("BaseException", "add_note args with_traceback")]),
  ("ReferenceError", [("BaseException", "add_note args with_traceback")]),
  ("ResourceWarning", [("BaseException", "add_note args with_traceback")]),
  ("RuntimeError", [("BaseException", "add_note args with_traceback")]),
  ("RuntimeWarning", [("BaseException", "add_note args with_traceback")]),
  ("StopAsyncIteration", [("BaseException", "add_note args with_traceback")]),
  ("StopIteration", [
    ("StopIteration", "value"),
    ("BaseException", "add_note args with_traceback")]),
  ("SyntaxError", [
    ("SyntaxError", "end_lineno end_offset filename lineno msg offset print_file_and_line " ++
      "text"),
    ("BaseException", "add_note args with_traceback")]),
  ("SyntaxWarning", [("BaseException", "add_note args with_traceback")]),
  ("SystemError", [("BaseException", "add_note args with_traceback")]),
  ("SystemExit", [("SystemExit", "code"), ("BaseException", "add_note args with_traceback")]),
  ("TabError", [
    ("SyntaxError", "end_lineno end_offset filename lineno msg offset print_file_and_line " ++
      "text"),
    ("BaseException", "add_note args with_traceback")]),
  ("TimeoutError", [
    ("OSError", "characters_written errno filename filename2 strerror"),
    ("BaseException", "add_note args with_traceback")]),
  ("TypeError", [("BaseException", "add_note args with_traceback")]),
  ("UnboundLocalError", [("NameError", "name"), ("BaseException", "add_note args with_traceback")]),
  ("UnicodeDecodeError", [
    ("UnicodeDecodeError", "encoding end object reason start"),
    ("BaseException", "add_note args with_traceback")]),
  ("UnicodeEncodeError", [
    ("UnicodeEncodeError", "encoding end object reason start"),
    ("BaseException", "add_note args with_traceback")]),
  ("UnicodeError", [("BaseException", "add_note args with_traceback")]),
  ("UnicodeTranslateError", [
    ("UnicodeTranslateError", "encoding end object reason start"),
    ("BaseException", "add_note args with_traceback")]),
  ("UnicodeWarning", [("BaseException", "add_note args with_traceback")]),
  ("UserWarning", [("BaseException", "add_note args with_traceback")]),
  ("ValueError", [("BaseException", "add_note args with_traceback")]),
  ("Warning", [("BaseException", "add_note args with_traceback")]),
  ("ZeroDivisionError", [("BaseException", "add_note args with_traceback")]),
  ("bool", [
    ("int", "as_integer_ratio bit_count bit_length conjugate denominator from_bytes imag " ++
      "is_integer numerator real to_bytes")]),
  ("builtin_function_or_method", []),
  ("bytearray", [
    ("bytearray", "append capitalize center clear copy count decode endswith expandtabs " ++
      "extend find fromhex hex index insert isalnum isalpha isascii isdigit " ++
      "islower isspace istitle isupper join ljust lower lstrip maketrans " ++
      "partition pop remove removeprefix removesuffix replace reverse rfind " ++
      "rindex rjust rpartition rsplit rstrip split splitlines startswith strip " ++
      "swapcase title translate upper zfill")]),
  ("bytes", [
    ("bytes", "capitalize center count decode endswith expandtabs find fromhex hex index " ++
      "isalnum isalpha isascii isdigit islower isspace istitle isupper join ljust " ++
      "lower lstrip maketrans partition removeprefix removesuffix replace rfind " ++
      "rindex rjust rpartition rsplit rstrip split splitlines startswith strip " ++
      "swapcase title translate upper zfill")]),
  ("bytes_iterator", []),
  ("classmethod", []),
  ("classmethod_descriptor", []),
  ("complex", [("complex", "conjugate imag real")]),
  ("dataclasses.FrozenInstanceError", [
    ("AttributeError", "name obj"),
    ("BaseException", "add_note args with_traceback")]),
  ("dict", [("dict", "clear copy fromkeys get items keys pop popitem setdefault update values")]),
  ("dict_itemiterator", []),
  ("dict_items", [("dict_items", "isdisjoint mapping")]),
  ("dict_keyiterator", []),
  ("dict_keys", [("dict_keys", "isdisjoint mapping")]),
  ("dict_reverseitemiterator", []),
  ("dict_reversekeyiterator", []),
  ("dict_reversevalueiterator", []),
  ("dict_valueiterator", []),
  ("dict_values", [("dict_values", "mapping")]),
  ("ellipsis", []),
  ("enumerate", []),
  ("filter", []),
  ("float", [("float", "as_integer_ratio conjugate fromhex hex imag is_integer real")]),
  ("frozenset", [
    ("frozenset", "copy difference intersection isdisjoint issubset issuperset " ++
      "symmetric_difference union")]),
  ("function", []),
  ("generator", [
    ("generator", "close gi_code gi_frame gi_running gi_suspended gi_yieldfrom send throw")]),
  ("getset_descriptor", []),
  ("int", [
    ("int", "as_integer_ratio bit_count bit_length conjugate denominator from_bytes imag " ++
      "is_integer numerator real to_bytes")]),
  ("iterator", []),
  ("json.decoder.JSONDecodeError", [
    ("BaseException", "add_note args with_traceback"),
    ("json.decoder.JSONDecodeError", "colno doc lineno msg pos")]),
  ("list", [("list", "append clear copy count extend index insert pop remove reverse sort")]),
  ("list_iterator", []),
  ("list_reverseiterator", []),
  ("longrange_iterator", []),
  ("map", []),
  ("member_descriptor", []),
  ("memoryview", [
    ("memoryview", "_from_flags c_contiguous cast contiguous f_contiguous format hex " ++
      "itemsize nbytes ndim obj readonly release shape strides suboffsets " ++
      "tobytes tolist toreadonly")]),
  ("method", []),
  ("method-wrapper", []),
  ("method_descriptor", []),
  ("property", [("property", "deleter fdel fget fset getter setter")]),
  ("range", [("range", "count index start step stop")]),
  ("range_iterator", []),
  ("reversed", []),
  ("set", [
    ("set", "add clear copy difference difference_update discard intersection " ++
      "intersection_update isdisjoint issubset issuperset pop remove " ++
      "symmetric_difference symmetric_difference_update union update")]),
  ("set_iterator", []),
  ("staticmethod", []),
  ("str", [
    ("str", "capitalize casefold center count encode endswith expandtabs find format " ++
      "format_map index isalnum isalpha isascii isdecimal isdigit isidentifier " ++
      "islower isnumeric isprintable isspace istitle isupper join ljust lower lstrip " ++
      "maketrans partition removeprefix removesuffix replace rfind rindex rjust " ++
      "rpartition rsplit rstrip split splitlines startswith strip swapcase title " ++
      "translate upper zfill")]),
  ("str_ascii_iterator", []),
  ("str_iterator", []),
  ("super", []),
  ("sys.flags", [
    ("sys.flags", "bytes_warning debug dev_mode dont_write_bytecode hash_randomization " ++
      "ignore_environment inspect int_max_str_digits interactive isolated " ++
      "n_fields n_sequence_fields n_unnamed_fields no_site no_user_site " ++
      "optimize quiet safe_path utf8_mode verbose warn_default_encoding"),
    ("tuple", "count index")]),
  ("sys.float_info", [
    ("sys.float_info", "dig epsilon mant_dig max max_10_exp max_exp min min_10_exp min_exp " ++
      "n_fields n_sequence_fields n_unnamed_fields radix rounds"),
    ("tuple", "count index")]),
  ("sys.hash_info", [
    ("sys.hash_info", "algorithm cutoff hash_bits imag inf modulus n_fields " ++
      "n_sequence_fields n_unnamed_fields nan seed_bits width"),
    ("tuple", "count index")]),
  ("sys.int_info", [
    ("sys.int_info", "bits_per_digit default_max_str_digits n_fields n_sequence_fields " ++
      "n_unnamed_fields sizeof_digit str_digits_check_threshold"),
    ("tuple", "count index")]),
  ("sys.version_info", [
    ("sys.version_info", "major micro minor n_fields n_sequence_fields n_unnamed_fields " ++
      "releaselevel serial"),
    ("tuple", "count index")]),
  ("traceback", [("traceback", "tb_frame tb_lasti tb_lineno tb_next")]),
  ("tuple", [("tuple", "count index")]),
  ("tuple_iterator", []),
  ("type", [("type", "mro")]),
  ("types.GenericAlias", []),
  ("types.UnionType", []),
  ("typing._AnnotatedAlias", [
    ("typing._AnnotatedAlias", "_inst _name copy_with"),
    ("typing._GenericAlias", "_determine_new_args _make_substitution")]),
  ("typing._AnyMeta", [("type", "mro")]),
  ("typing._GenericAlias", [
    ("typing._GenericAlias", "_determine_new_args _inst _make_substitution _name copy_with")]),
  ("typing._LiteralGenericAlias", [
    ("typing._GenericAlias", "_determine_new_args _make_substitution copy_with"),
    ("typing._LiteralGenericAlias", "_inst _name")]),
  ("typing._LiteralSpecialForm", [("typing._SpecialForm", "_getitem _name")]),
  ("typing._SpecialForm", [("typing._SpecialForm", "_getitem _name")]),
  ("typing._SpecialGenericAlias", [
    ("typing._SpecialGenericAlias", "_inst _name _nparams copy_with")]),
  ("typing._TupleType", [
    ("typing._SpecialGenericAlias", "copy_with"),
    ("typing._TupleType", "_inst _name _nparams")]),
  ("typing._UnionGenericAlias", [
    ("typing._UnionGenericAlias", "_inst _name copy_with"),
    ("typing._GenericAlias", "_determine_new_args _make_substitution")]),
  ("wrapper_descriptor", []),
  ("zip", [])
]

/-- The class methods and static methods among the attributes of `cpythonInventory`, as
`(owner, name, kind)`, the kind `classmethod` or `staticmethod`. -/
def cpythonMethodKinds : List (String × String × String) := [
  ("bytearray", "fromhex", "classmethod"),
  ("bytearray", "maketrans", "staticmethod"),
  ("bytes", "fromhex", "classmethod"),
  ("bytes", "maketrans", "staticmethod"),
  ("dict", "fromkeys", "classmethod"),
  ("float", "fromhex", "classmethod"),
  ("int", "from_bytes", "classmethod"),
  ("memoryview", "_from_flags", "classmethod"),
  ("str", "maketrans", "staticmethod")
]

/-- The lines that `cpython_inventory.py` prints for `cpythonInventory` and
`cpythonMethodKinds`. -/
def inventoryLines : List String :=
  (cpythonInventory.map fun (t, groups) =>
    "\t".intercalate (t :: groups.filterMap fun (o, ns) =>
      if ns.isEmpty then none else some s!"{o}:{ns}")) ++
  cpythonMethodKinds.map fun (o, n, k) => s!"kind\t{o}.{n}\t{k}"

/-- The keys of `cpythonInventory`. -/
def inventoryTypes : Std.HashSet String :=
  cpythonInventory.foldl (fun s (t, _) => s.insert t) {}

/-- The owner of each attribute of each type of `cpythonInventory`: `(type, name) ↦ owner`. -/
def inventoryOwners : Std.HashMap (String × String) String :=
  cpythonInventory.foldl (fun m (t, groups) => groups.foldl (fun m (o, ns) =>
    (ns.splitOn " ").foldl (fun m n => if n.isEmpty then m else m.insert (t, n) o) m) m) {}

/-- The types of `cpythonInventory` that have each attribute, with its owner there:
`name ↦ [(type, owner)]`. -/
def inventoryByName : Std.HashMap String (List (String × String)) :=
  inventoryOwners.fold (fun m (t, n) o => m.alter n fun l => some ((t, o) :: l.getD [])) {}

/-- The class of `t`'s MRO that owns its attribute `n`, if `t` has it. -/
def inventoryOwner? (t n : String) : Option String :=
  inventoryOwners.get? (t, n)

end

end StrataPython.Admission
