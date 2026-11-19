/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.AwsScript
public import StrataPython.Admission.Builtins
meta import StrataPython.Admission.AwsScript
meta import StrataPython.Admission.Builtins

/-! # The lists that the rule `output-channel` was checked against

The rule `output-channel` (`StrataPython/Admission/AwsScript.lean`) rejects the builtins that
write output. Its claim, that a script writes output only through its task model, also needs that
no exception escapes `main` (an escaping exception, e.g. `KeyboardInterrupt`, writes a traceback)
and that the program that runs the script ignores warnings. These tests pin what the admission
pass admits: its builtins, its modules with their members, and the members of `sys` and `json`
that it admits when a model of them is given. Of these, only `print` writes output when it is
called. Every exception class writes when it escapes, which the first condition rules out, and the
rule also rejects `SystemExit`, which exits with a message. Adding a name to one of these lists, or
removing one, fails a test here: then check that a name that is added writes no output, or add it
to `outputNames`, and update the pin.
-/

namespace StrataPython.Admission.AwsScriptTest

open StrataPython.Admission

-- Sorted, so that only an added or removed name fails the test.
#guard admittedBuiltins.mergeSort (· ≤ ·) ==
  ["ArithmeticError", "AssertionError", "AttributeError", "BaseException", "EOFError", "Exception",
   "FileNotFoundError", "FloatingPointError", "GeneratorExit", "IndexError", "KeyError",
   "KeyboardInterrupt", "LookupError", "MemoryError", "NameError", "NotImplementedError", "OSError",
   "OverflowError", "RecursionError", "RuntimeError", "StopAsyncIteration", "StopIteration",
   "SystemError", "SystemExit", "TypeError", "UnboundLocalError", "UnicodeDecodeError",
   "UnicodeEncodeError", "UnicodeError", "ValueError", "ZeroDivisionError", "all", "any", "bool",
   "classmethod", "complex", "dict", "enumerate", "float", "frozenset", "getattr", "hasattr", "id",
   "int", "isinstance", "iter", "len", "list", "map", "max", "min", "next", "object", "print",
   "property", "range", "reversed", "set", "setattr", "sorted", "staticmethod", "str", "sum",
   "super", "tuple", "type", "zip"]

#guard admittedModules ==
  [("typing", ["TypedDict", "Optional", "List", "Dict", "Set", "Tuple", "Union", "Literal",
     "Annotated", "Required", "NotRequired", "Any", "Never", "NoReturn"]),
   ("dataclasses", ["dataclass", "FrozenInstanceError"])]

#guard sysAdmittedMembers ==
  ["argv", "version", "version_info", "hexversion", "platform", "byteorder", "executable",
   "maxsize", "maxunicode", "flags", "float_info", "int_info", "hash_info", "getrecursionlimit",
   "get_int_max_str_digits"]

#guard jsonAdmittedMembers == ["loads", "dumps", "JSONDecodeError"]

-- The admitted builtins that write output are exactly `print` and `SystemExit`, and the rule
-- rejects both.
#guard admittedBuiltins.filter AwsScript.outputNames.contains == ["print", "SystemExit"]

end StrataPython.Admission.AwsScriptTest
