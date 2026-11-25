#!/usr/bin/env python3
"""Generate the rule-validity case corpus.

    python3.13 tests/rule_validity_gen.py           # writes the case file

A case is an admitted module that exercises one rule, and nothing else. It
carries no expected outcome: `rule_validity.py` executes it under CPython and
takes that as the oracle, so a case can only be wrong by failing to reach the
rule -- never by encoding a wrong expectation. That is why this file is sources
and not a table of answers.

The bytes cases are generated because they are uniform. The syntax and transfer
cases are written out because each has to reach a specific protocol step, and a
template cannot know whether it did.
"""

from __future__ import annotations

import json
import os

import sys as _sys, os as _os
_sys.path.insert(0, _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))
import paths
paths.on_path()
OUT = paths.data("rule_validity_cases.json")

# `bytes` literals are outside the admitted subset, so a bytes receiver arrives
# through `str.encode`, and every bytes-typed argument does too.
BYTES_SETUP = 'b = "Alpha Beta".encode()\n'

#: rule suffix -> the expressions to bind. A second entry is a distinct outcome
#: for the same rule, usually the raising one.
BYTES: dict[str, list[tuple[str, str]]] = {
    "capitalize": [("normal", "b.capitalize()")],
    "center": [("width", "b.center(20)"),
               ("fill", 'b.center(20, "-".encode())')],
    "count": [("normal", 'b.count("a".encode())')],
    "decode": [("normal", "b.decode()")],
    "endswith": [("normal", 'b.endswith("a".encode())')],
    "expandtabs": [("normal", "b.expandtabs()")],
    "find": [("present", 'b.find("A".encode())'),
             ("absent", 'b.find("zz".encode())')],
    "fromhex": [("normal", 'b.fromhex("41")')],
    "hex": [("normal", "b.hex()")],
    "index": [("present", 'b.index("A".encode())'),
              ("absent", 'b.index("zz".encode())')],
    "isalnum": [("normal", "b.isalnum()")],
    "isalpha": [("normal", "b.isalpha()")],
    "isascii": [("normal", "b.isascii()")],
    "isdigit": [("normal", "b.isdigit()")],
    "islower": [("normal", "b.islower()")],
    "isspace": [("normal", "b.isspace()")],
    "istitle": [("normal", "b.istitle()")],
    "isupper": [("normal", "b.isupper()")],
    "join": [("normal", '"-".encode().join([b, b])')],
    "ljust": [("normal", "b.ljust(20)")],
    "lower": [("normal", "b.lower()")],
    "lstrip": [("default", "b.lstrip()"),
               ("chars", 'b.lstrip("Al".encode())')],
    "maketrans": [("normal", 'b.maketrans("a".encode(), "b".encode())')],
    "partition": [("present", 'b.partition(" ".encode())'),
                  ("absent", 'b.partition("zz".encode())'),
                  ("empty_separator", 'b.partition("".encode())')],
    "removeprefix": [("normal", 'b.removeprefix("Al".encode())')],
    "removesuffix": [("normal", 'b.removesuffix("ta".encode())')],
    "replace": [("normal", 'b.replace("a".encode(), "b".encode())')],
    "rfind": [("present", 'b.rfind("a".encode())'),
              ("absent", 'b.rfind("zz".encode())')],
    "rindex": [("present", 'b.rindex("a".encode())'),
               ("absent", 'b.rindex("zz".encode())')],
    "rjust": [("normal", "b.rjust(20)")],
    "rpartition": [("normal", 'b.rpartition(" ".encode())'),
                   ("empty_separator", 'b.rpartition("".encode())')],
    "rsplit": [("default", "b.rsplit()"),
               ("sep", 'b.rsplit(" ".encode())'),
               ("empty_separator", 'b.rsplit("".encode())')],
    "rstrip": [("normal", "b.rstrip()")],
    "split": [("default", "b.split()"),
              ("sep", 'b.split(" ".encode())'),
              ("empty_separator", 'b.split("".encode())')],
    "splitlines": [("normal", "b.splitlines()")],
    "startswith": [("normal", 'b.startswith("A".encode())')],
    "strip": [("normal", "b.strip()")],
    "swapcase": [("normal", "b.swapcase()")],
    "title": [("normal", "b.title()")],
    "translate": [
        ("normal", 'b.translate(b.maketrans("a".encode(), "b".encode()))')],
    "upper": [("normal", "b.upper()")],
    "zfill": [("normal", "b.zfill(20)")],
}

# A class with an attribute, reused by the attribute cases.
OBJ = "class C:\n    def __init__(self):\n        self.x = 1\n\no = C()\n"

# `Required` and `NotRequired` are 3.11; `ReadOnly` is 3.13 (PEP 705), so it is
# imported only by the case that needs it, which carries `min_python`. Importing
# it here made four cases raise `ImportError` under the 3.12 the build host
# provides -- a portability bug in the corpus, not a finding about the analyzer.
TD = (
    "from typing import TypedDict, Required, NotRequired\n"
    "\n"
    "class T(TypedDict):\n"
)

TD_READONLY = (
    "from typing import TypedDict, ReadOnly\n"
    "\n"
    "class T(TypedDict):\n"
)

# A chain of 1100 calls, deeper than CPython's default recursion limit of 1000 frames.
DEEP_CHAIN = (
    "def f0(x):\n    return x\n\n"
    + "".join(f"def f{i}(x):\n    return f{i - 1}(x)\n\n" for i in range(1, 1100))
    + '\nr = 0\ntry:\n    x = f1099(0)\nexcept RecursionError:\n    r = "s"\n'
)

#: rule key -> cases. Each source is a whole admitted module.
SYNTAX: dict[str, list[tuple[str, str]]] = {
    "expr:name": [
        ("read", "a = 1\nb = a\n"),
        ("rebound", 'a = 1\na = "x"\nb = a\n'),
        # A local that its function binds only later: a read in a list or dict comprehension,
        # which CPython 3.12 inlines, and in a generator expression's first iterable, raises
        # UnboundLocalError; a read in a generator expression's body, which runs in a scope of
        # its own, raises NameError.
        ("unbound_in_list_comprehension",
         "def f():\n    return [x for _ in [1]]\n    x = 1\n\n\nr = f()\n"),
        ("unbound_in_dict_comprehension",
         "def f():\n    return {k: x for k in [1]}\n    x = 1\n\n\nr = f()\n"),
        ("unbound_in_generator_iterable",
         "def f():\n    return list(0 for _ in x)\n    x = [1]\n\n\nr = f()\n"),
        ("unbound_in_generator_body",
         "def f():\n    return list(x for _ in [1])\n    x = 1\n\n\nr = f()\n"),
    ],
    "expr:const": [
        ("each", 'i = 1\nf = 1.5\ns = "x"\nn = None\nt = True\nfa = False\n'),
    ],
    "expr:binop": [
        ("arithmetic", "i = 1 + 2\nd = 7 // 2\nm = 7 % 2\np = 2 ** 3\n"),
        ("true_divide_is_float", "f = 4 / 2\n"),
        ("str_concat", 's = "a" + "b"\nr = "a" * 3\n'),
        ("mixed_int_float", "v = 1 + 1.5\n"),
        ("zero_division", "v = 1 // 0\n"),
        ("str_plus_int", 'v = "a" + 1\n'),
        ("int_too_large_for_float",
         "n = 10 ** 400\n"
         "r = 0\n"
         "try:\n"
         "    f = n / 2\n"
         "except OverflowError:\n"
         "    r = \"s\"\n"),
        ("int_too_large_plus_float",
         "n = 10 ** 400\n"
         "r = 0\n"
         "try:\n"
         "    f = n + 1.0\n"
         "except OverflowError:\n"
         "    r = \"s\"\n"),
        ("int_pow_negative_overflow",
         "n = 10 ** 400\n"
         "r = 0\n"
         "try:\n"
         "    x = n ** -1\n"
         "except OverflowError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%s\" % n\n"
         "    r = 1\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_huge_int_in_tuple",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%s\" % (n,)\n"
         "    r = 1\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("percent_r_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%r\" % n\n"
         "    r = 1\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_list_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%s\" % [n]\n"
         "    r = 1\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_huge_int_in_dict",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%(a)s\" % {\"a\": n}\n"
         "    r = 1\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%s\" % (x,)\n"
         "    r = 1\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
        ("percent_s_of_deeply_nested_list_in_dict",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    v = \"%(a)s\" % {\"a\": x}\n"
         "    r = 1\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:unary": [
        ("each", "a = -1\nb = +1\nc = ~1\nd = -1.5\n"),
        ("not_a_number", 'v = -"a"\n'),
    ],
    "expr:not": [
        ("each", "a = not 0\nb = not [1]\nc = not None\n"),
    ],
    "expr:boolAnd": [
        ("truthy_left_yields_right", 'a = 1 and "x"\n'),
        ("falsy_left_yields_left", 'a = 0 and "x"\n'),
    ],
    "expr:boolOr": [
        ("falsy_left_yields_right", 'a = 0 or "x"\n'),
        ("truthy_left_yields_left", 'a = 1 or "x"\n'),
    ],
    "expr:cmp": [
        ("ordering", "a = 1 < 2\nb = 2 <= 2\nc = 3 > 4\n"),
        ("chained", "a = 1 < 2 < 3\nb = 1 < 0 < 3\n"),
        ("equality_across_types", 'a = "a" == 1\nb = None is None\n'),
        ("membership", "a = 1 in [1, 2]\nb = 5 not in [1, 2]\n"),
        ("unorderable", 'v = "a" < 1\n'),
        ("chained_call_rejected",
         "a = 1 < len([1]) < 3\n",
         "rejected"),
        ("eq_of_deeply_nested_lists",
         "x = []\n"
         "y = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "    y = [y]\n"
         "r = 0\n"
         "try:\n"
         "    b = x == y\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
        ("membership_unhashable_probe_in_dict",
         "d = {\"a\": 1}\n"
         "r = 0\n"
         "try:\n"
         "    v = [1] in d\n"
         "    r = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:ifexp": [
        ("takes_then", 'a = 1 if 1 else "x"\n'),
        ("takes_else", 'a = 1 if 0 else "x"\n'),
    ],
    "expr:call": [
        ("builtin", "n = len([1, 2])\ns = str(1)\n"),
        ("user", "def f(a):\n    return a + 1\n\nv = f(1)\n"),
        ("wrong_arity", "def f(a):\n    return a\n\nv = f()\n"),
        ("unicode_decode_error_no_arguments",
         "r = 0\n"
         "try:\n"
         "    e = UnicodeDecodeError()\n"
         "    r = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("attribute_error_name_keyword",
         "e = AttributeError(\"m\", name=\"x\")\n"
         "r = 1\n"),
        ("unicode_decode_error_five_arguments",
         "e = UnicodeDecodeError(\"utf-8\", \"x\".encode(), 0, 1, \"r\")\n"
         "r = 1\n"),
    ],
    "expr:attr": [
        ("present", OBJ + "v = o.x\n"),
        ("absent", OBJ + "v = o.nosuch\n"),
    ],
    "expr:subscr": [
        ("list_in_range", "xs = [1, 2]\nv = xs[0]\n"),
        ("list_out_of_range", "xs = [1, 2]\nv = xs[5]\n"),
        ("dict_present", 'd = {"k": 1}\nv = d["k"]\n'),
        ("dict_absent", 'd = {"k": 1}\nv = d["other"]\n'),
        ("str_index", 's = "ab"\nv = s[0]\n'),
        ("tuple_index", 't = (1, "a")\nv = t[1]\n'),
        ("wrong_index_type", 't = (1, 2)\nv = t["k"]\n'),
    ],
    "expr:listlit": [("mixed", 'xs = [1, "a"]\nempty = []\n')],
    "expr:dictlit": [
        ("mixed", 'd = {"a": 1, "b": "s"}\nempty = {}\n'),
        ("unhashable_key_raises",
         "r = 0\n"
         "try:\n"
         "    c = {[]: 1}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("frozen_dataclass_list_field_dict_literal",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "r = 0\n"
         "try:\n"
         "    s = {p: 1}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("items_view_in_tuple_key",
         "d = {\"a\": 1}\n"
         "k = d.items()\n"
         "r = 0\n"
         "try:\n"
         "    s = {(1, k): 2}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:setlit": [
        ("normal", "s = {1, 2}\n"),
        ("unhashable_nested_element_raises",
         "r = 0\n"
         "try:\n"
         "    c = {(1, [2])}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("frozen_dataclass_list_field_set_literal",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "r = 0\n"
         "try:\n"
         "    s = {p}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("frozen_dataclass_in_tuple_set_literal",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "r = 0\n"
         "try:\n"
         "    s = {(1, p)}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("keys_view_in_set_literal",
         "d = {\"a\": 1}\n"
         "k = d.keys()\n"
         "r = 0\n"
         "try:\n"
         "    s = {k}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("deep_tuple_beyond_fuel_set_literal",
         "r = 0\n"
         "try:\n"
         "    c = {((((((1, [2]),),),),),)}\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("values_view_hashes_by_identity",
         "d = {\"a\": 1}\n"
         "v = d.values()\n"
         "s = {v}\n"
         "r = 1\n"),
    ],
    "expr:tuplelit": [("mixed", 't = (1, "a")\nempty = ()\n')],
    "expr:fstr": [
        ("interpolates", 'n = 1\ns = f"n={n}"\n'),
        ("fstring_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    s = f\"{n}\"\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:listComp": [
        ("normal", "xs = [i + 1 for i in range(3)]\n"),
        ("filtered", "xs = [i for i in range(5) if i > 2]\n"),
    ],
    "expr:setComp": [
        ("normal", "s = {i for i in range(3)}\n"),
        ("set_comprehension_unhashable_element",
         "xs = [1]\n"
         "r = 0\n"
         "try:\n"
         "    v = {[x] for x in xs}\n"
         "    r = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:dictComp": [
        ("normal", "d = {i: str(i) for i in range(3)}\n"),
        ("dict_comprehension_unhashable_key",
         "xs = [1]\n"
         "r = 0\n"
         "try:\n"
         "    v = {[x]: 1 for x in xs}\n"
         "    r = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "expr:genComp": [
        ("lazy", "g = (i for i in range(3))\nvals = list(g)\n"),
    ],
    "expr:yield": [
        ("values", "def g():\n    yield 1\n    yield 2\n\nvals = list(g())\n"),
    ],
    "expr:yieldFrom": [
        ("delegates", "def g():\n    yield from [1, 2]\n\nvals = list(g())\n"),
    ],
    "target:name": [
        ("retypes", 'a = 1\na = "x"\n'),
    ],
    "target:tuple": [
        ("from_tuple", 'a, b = 1, "x"\n'),
        ("from_list", "a, b = [1, 2]\n"),
        ("length_mismatch", "a, b = [1, 2, 3]\n"),
    ],
    "target:attr": [
        ("retypes", OBJ + 'o.x = "s"\nv = o.x\n'),
        ("declared_attribute", OBJ + "o.x = 2\nv = o.x\n"),
    ],
    "target:subscript": [
        ("list_slot", 'xs = [1, 2]\nxs[0] = "s"\nv = xs[0]\n'),
        ("dict_insert", 'd = {}\nd["k"] = 1\nv = d["k"]\n'),
        ("list_out_of_range", "xs = [1]\nxs[5] = 1\n"),
        ("immutable_receiver", 't = (1, 2)\nt[0] = 1\n'),
        ("frozen_dataclass_list_field_dict_store",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "d = {}\n"
         "r = 0\n"
         "try:\n"
         "    d[p] = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("list_store_str_index",
         "xs = [1]\n"
         "r = 0\n"
         "try:\n"
         "    xs[\"a\"] = 2\n"
         "    r = 1\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "stmt:assign": [
        ("chained", "a = b = 1\n"),
        ("single", "a = 1\n"),
        ("chained_display_rejected",
         "a = b = [1]\n",
         "rejected"),
    ],
    "stmt:annAssign": [
        ("with_value", "a: int = 1\n"),
        ("bare_leaves_unbound", "a: int\nb = 1\n"),
        ("annotation_after_del",
         "T = 1\n"
         "r = 0\n"
         "if len(\"a\") > 0:\n"
         "    del T\n"
         "    try:\n"
         "        x: T = 1\n"
         "    except NameError:\n"
         "        r = \"s\"\n",
         "rejected"),
        ("annotation_after_del_through_loop",
         "T = 1\n"
         "r = 0\n"
         "for i in range(2):\n"
         "    try:\n"
         "        x: T = 1\n"
         "    except NameError:\n"
         "        r = \"s\"\n"
         "    if i == 0:\n"
         "        del T\n",
         "rejected"),
        ("annotation_after_rebind_in_loop",
         "class K:\n"
         "    pass\n"
         "\n"
         "\n"
         "T = K\n"
         "r = 0\n"
         "for i in range(2):\n"
         "    try:\n"
         "        x: T = 1\n"
         "    except NameError:\n"
         "        r = \"s\"\n"
         "    del T\n"
         "    T = K\n",
         "rejected"),
    ],
    "stmt:exprS": [
        ("discards_value", "xs = [1]\nxs.append(2)\nn = len(xs)\n"),
    ],
    "stmt:pass": [("only", "pass\na = 1\n")],
    "stmt:if": [
        ("takes_else", 'a = 0\nif a:\n    v = 1\nelse:\n    v = "x"\n'),
        ("takes_then", 'a = 1\nif a:\n    v = 1\nelse:\n    v = "x"\n'),
        ("elif_chain",
         'n = 2\nif n == 1:\n    v = "one"\nelif n == 2:\n    v = 2\n'
         'else:\n    v = None\n'),
        ("no_else_may_leave_unbound", "a = 0\nif a:\n    v = 1\nn = 0\n"),
    ],
    "stmt:while": [
        ("counts", "i = 0\nwhile i < 3:\n    i = i + 1\n"),
        ("never_runs", 'i = 5\nv = "before"\nwhile i < 3:\n    v = 1\n'),
        ("else_runs_without_break",
         "i = 0\nwhile i < 2:\n    i = i + 1\nelse:\n    done = 1\n"),
    ],
    "stmt:for": [
        ("over_range", "t = 0\nfor i in range(3):\n    t = t + i\n"),
        ("over_list", 'last = None\nfor x in [1, "a"]:\n    last = x\n'),
        ("empty_leaves_target_unbound", "for x in []:\n    v = x\nn = 0\n"),
        ("else_runs_without_break",
         "for i in range(2):\n    pass\nelse:\n    done = 1\n"),
    ],
    "stmt:break": [
        ("exits_loop", "t = 0\nfor i in range(5):\n    if i == 2:\n"
                       "        break\n    t = t + i\n"),
        ("skips_else", "for i in range(5):\n    break\nelse:\n    done = 1\n"
                       "after = 1\n"),
    ],
    "stmt:continue": [
        ("skips_rest", "i = 0\nt = 0\nwhile i < 5:\n    i = i + 1\n"
                       "    if i == 2:\n        continue\n    t = t + i\n"),
    ],
    "stmt:return": [
        ("value", "def f():\n    return 1\n\nv = f()\n"),
        ("bare_returns_none", "def f():\n    return\n\nv = f()\n"),
        ("falls_off_end_returns_none", "def f():\n    a = 1\n\nv = f()\n"),
        ("from_branch", "def f(n):\n    if n:\n        return 1\n"
                        '    return "x"\n\nv = f(0)\n'),
    ],
    "stmt:raise": [
        ("caught", 'try:\n    raise ValueError("x")\nexcept ValueError as e:\n'
                   "    v = 1\n"),
        ("escapes", 'raise ValueError("x")\n'),
        ("from_function", 'def f():\n    raise KeyError("k")\n\nf()\n'),
    ],
    "stmt:try": [
        ("else_on_normal", "try:\n    v = 1\nexcept ValueError as e:\n"
                           "    v = 2\nelse:\n    w = 3\n"),
        ("handler_on_raise", "xs = [1]\ntry:\n    v = xs[5]\n"
                             "except IndexError as e:\n    v = 0\n"),
        ("finally_after_normal", "try:\n    v = 1\nfinally:\n    f = 1\n"),
        ("handler_matches_base", 'xs = [1]\ntry:\n    v = xs[5]\n'
                                 "except LookupError as e:\n    v = 0\n"),
        ("unmatched_escapes", 'xs = [1]\ntry:\n    v = xs[5]\n'
                              "except KeyError as e:\n    v = 0\n"),
    ],
    "stmt:assert": [
        ("holds", "a = 1\nassert a\nv = 2\n"),
        ("fails", "a = 0\nassert a\nv = 2\n"),
    ],
    "stmt:del": [
        ("name", "a = 1\nb = 2\ndel a\n"),
        # `del` on a subscript would move a container's shape mid-analysis, so
        # the subset rejects it rather than modelling it. Recorded here so the
        # boundary is asserted and not merely asserted-about.
        ("dict_key_rejected", 'd = {"k": 1}\ndel d["k"]\n', "rejected"),
    ],
    "ann:atom": [
        ("int_holds", "a: int = 1\n"),
        ("str_holds", 'a: str = "x"\n'),
    ],
    "ann:generic": [
        ("list_of_int", "xs: list[int] = [1, 2]\nv = xs[0]\n"),
        ("dict_of_str_int", 'd: dict[str, int] = {"a": 1}\nv = d["a"]\n'),
    ],
    "ann:union": [
        ("takes_int", "a: int | None = 1\n"),
        ("takes_none", "a: int | None = None\n"),
    ],
    "ann:literal": [
        ("holds", 'from typing import Literal\n\na: Literal["x"] = "x"\n'),
    ],
    "ann:any": [
        ("admits_anything", "from typing import Any\n\na: Any = 1\n"),
    ],
    "ann:required": [
        ("present", TD + "    a: Required[int]\n\nt: T = {\"a\": 1}\n"
                    'v = t["a"]\n'),
    ],
    "ann:notRequired": [
        ("absent_key_raises",
         TD + "    a: Required[int]\n    b: NotRequired[str]\n\n"
         't: T = {"a": 1}\nv = t["b"]\n'),
        ("present_key_reads",
         TD + "    a: Required[int]\n    b: NotRequired[str]\n\n"
         't: T = {"a": 1, "b": "s"}\nv = t["b"]\n'),
        # Through a parameter, the key may be missing, and its read may raise KeyError.
        ("absent_key_raises_through_parameter",
         TD + "    a: Required[int]\n    b: NotRequired[str]\n\n\n"
         'def f(t: T) -> str:\n    return t["b"]\n\n\nv = f({"a": 1})\n'),
        ("required_key_reads_through_parameter",
         TD + "    a: Required[int]\n    b: NotRequired[str]\n\n\n"
         'def f(t: T) -> int:\n    return t["a"]\n\n\nv = f({"a": 1})\n'),
    ],
    "ann:readOnly": [
        ("reads", TD_READONLY + "    a: ReadOnly[int]\n\nt: T = {\"a\": 1}\n"
                 'v = t["a"]\n', None, (3, 13)),
    ],
}

#: transfer claim id -> cases. These reach a specific step of a hand-written
#: protocol walk, which is why each is written rather than generated.
TRANSFERS: dict[str, list[tuple[str, str]]] = {
    "transfer:truth-bool-then-len": [
        ("dunder_bool_wins",
         "class C:\n    def __bool__(self):\n        return False\n"
         "    def __len__(self):\n        return 5\n\n"
         'o = C()\nv = 1 if o else "x"\n'),
        ("falls_back_to_len",
         "class C:\n    def __len__(self):\n        return 0\n\n"
         'o = C()\nv = 1 if o else "x"\n'),
        ("neither_is_true",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         'o = C()\nv = 1 if o else "x"\n'),
        ("bool_returning_non_bool",
         "class C:\n    def __bool__(self):\n        return 1\n\n"
         'o = C()\nv = 1 if o else "x"\n'),
    ],
    "transfer:binop-reflected-on-notimplemented": [
        ("radd_runs",
         "class C:\n    def __radd__(self, other):\n        return 7\n\n"
         "o = C()\nv = 1 + o\n"),
        ("both_decline",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         "o = C()\nv = 1 + o\n"),
    ],
    "transfer:binop-subclass-reflected-first": [
        ("subclass_radd_precedes_base_add",
         "class B:\n    def __add__(self, other):\n        return 1\n"
         "    def __radd__(self, other):\n        return 2\n\n"
         "class D(B):\n    def __radd__(self, other):\n        return 3\n\n"
         "v = B() + D()\n"),
    ],
    "transfer:membership-contains-then-iter-then-getitem": [
        ("contains_wins",
         "class C:\n    def __contains__(self, item):\n        return True\n\n"
         "o = C()\nv = 99 in o\n"),
        ("iter_fallback",
         "class C:\n    def __iter__(self):\n        return iter([1, 2])\n\n"
         "o = C()\nv = 2 in o\n"),
        ("getitem_fallback",
         "class C:\n    def __getitem__(self, i):\n        if i > 1:\n"
         "            raise IndexError(i)\n        return i\n\n"
         "o = C()\nv = 1 in o\nw = 9 in o\n"),
    ],
    "transfer:membership-getitem-stop-is-false": [
        ("indexerror_subclass_means_absent",
         "class PastEnd(IndexError):\n    pass\n\n"
         "class C:\n    def __getitem__(self, i):\n        if i > 1:\n"
         "            raise PastEnd(i)\n        return i\n\n"
         "o = C()\nv = 9 in o\n"),
    ],
    "transfer:comparison-reflected": [
        ("reflected_lt",
         "class C:\n    def __gt__(self, other):\n        return True\n\n"
         "o = C()\nv = 1 < o\n"),
        ("eq_defaults_to_identity",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         "o = C()\np = C()\nsame = o == o\nother = o == p\n"),
    ],
    "transfer:iteration-getitem-fallback": [
        ("no_iter_uses_getitem",
         "class C:\n    def __getitem__(self, i):\n        if i > 2:\n"
         "            raise IndexError(i)\n        return i\n\n"
         "seen = []\nfor x in C():\n    seen.append(x)\n"),
    ],
    "transfer:iteration-stopiteration-ends-loop": [
        ("generator_exhausts",
         "def g():\n    yield 1\n    yield 2\n\n"
         "seen = []\nfor x in g():\n    seen.append(x)\n"),
        ("empty_body_never_runs",
         'v = "before"\nfor x in []:\n    v = x\n'),
    ],
    "transfer:iteration-unpack-arity": [
        ("pairs_unpack",
         'd = {"a": 1}\nks = []\nfor k, v in d.items():\n    ks.append(k)\n'),
        ("wrong_arity_raises", "for a, b in [(1, 2, 3)]:\n    v = a\n"),
    ],
    "transfer:attr-instance-then-mro": [
        ("instance_shadows_class",
         "class B:\n    def m(self):\n        return 1\n\n"
         "class D(B):\n    def m(self):\n        return 2\n\n"
         "v = D().m()\n"),
        ("inherited_from_base",
         "class B:\n    def m(self):\n        return 1\n\n"
         "class D(B):\n    def __init__(self):\n        self.x = 1\n\n"
         "v = D().m()\n"),
    ],
    "transfer:attr-miss-is-attributeerror": [
        ("miss_raises",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         "o = C()\nv = o.nosuch\n"),
        # The hook that would otherwise answer the miss is not admitted, which
        # is what makes the AttributeError above the whole answer.
        ("getattr_hook_rejected",
         "class C:\n    def __getattr__(self, name):\n        return 7\n\n"
         "o = C()\nv = o.nosuch\n", "rejected"),
    ],
    "transfer:attr-write-then-read": [
        ("write_visible",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         'o = C()\no.x = "s"\nv = o.x\n'),
    ],
    "transfer:subscript-getitem-dunder": [
        ("user_getitem",
         "class C:\n    def __getitem__(self, i):\n        return i * 2\n\n"
         "o = C()\nv = o[3]\n"),
        ("getitem_raises",
         "class C:\n    def __getitem__(self, i):\n"
         "        raise KeyError(i)\n\n"
         "o = C()\nv = o[3]\n"),
    ],
    "transfer:subscript-setitem-dunder": [
        ("user_setitem",
         "class C:\n    def __init__(self):\n        self.seen = 0\n"
         "    def __setitem__(self, i, value):\n        self.seen = i\n\n"
         "o = C()\no[2] = 1\nv = o.seen\n"),
    ],
    "transfer:len-calls-dunder-len": [
        ("user_len",
         "class C:\n    def __len__(self):\n        return 3\n\n"
         "v = len(C())\n"),
        ("negative_len_raises",
         "class C:\n    def __len__(self):\n        return -1\n\n"
         "v = len(C())\n"),
        ("non_int_len_raises",
         'class C:\n    def __len__(self):\n        return "x"\n\n'
         "v = len(C())\n"),
        ("no_len_raises",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         "v = len(C())\n"),
    ],
    "transfer:str-calls-dunder-str": [
        ("user_str",
         'class C:\n    def __str__(self):\n        return "c"\n\n'
         "v = str(C())\n"),
        ("default_str_is_repr_like",
         "class C:\n    def __init__(self):\n        self.x = 1\n\n"
         "v = str(C())\n"),
    ],
    "transfer:dict-get-default": [
        ("missing_yields_default",
         'd = {"a": 1}\nv = d.get("zz")\nw = d.get("zz", 0)\n'),
        ("present_yields_value", 'd = {"a": 1}\nv = d.get("a")\n'),
    ],
    "transfer:dict-pop-missing": [
        ("missing_raises", 'd = {"a": 1}\nv = d.pop("zz")\n'),
        ("missing_with_default", 'd = {"a": 1}\nv = d.pop("zz", 0)\n'),
    ],
    "transfer:dict-setdefault-inserts": [
        ("inserts_and_returns",
         'd = {}\nv = d.setdefault("k", 1)\nn = len(d)\n'),
    ],
    "transfer:dict-update-keywords": [
        ("keyword_keys", 'd = {"a": 1}\nd.update(b=2)\nv = d["b"]\n'),
        ("mapping_arg", 'd = {"a": 1}\nd.update({"b": 2})\nv = d["b"]\n'),
    ],
    "transfer:dict-view-types": [
        ("keys_values_items",
         'd = {"a": 1}\nk = d.keys()\nv = d.values()\ni = d.items()\n'),
    ],
    "transfer:try-else-only-on-normal": [
        ("else_skipped_on_raise",
         'xs = [1]\nw = "before"\ntry:\n    v = xs[5]\n'
         "except IndexError as e:\n    v = 0\nelse:\n    w = 1\n"),
    ],
    "transfer:finally-on-every-completion": [
        ("after_raise",
         "xs = [1]\nf = 0\ntry:\n    v = xs[5]\nexcept IndexError as e:\n"
         "    v = 0\nfinally:\n    f = 1\n"),
        ("after_return",
         "def h():\n    try:\n        return 1\n    finally:\n"
         "        pass\n\nv = h()\n"),
        ("after_break",
         "f = 0\nfor i in range(3):\n    try:\n        break\n"
         "    finally:\n        f = 1\n"),
    ],
    "transfer:handler-matches-subclass": [
        ("base_catches_derived",
         "class MyError(ValueError):\n    pass\n\n"
         "try:\n    raise MyError(1)\nexcept ValueError as e:\n    v = 1\n"),
    ],
    "transfer:handler-target-cleanup": [
        ("target_unbound_after_handler",
         "xs = [1]\nkept = None\ntry:\n    v = xs[5]\n"
         "except IndexError as e:\n    kept = e\n    v = 0\nafter = 1\n"),
    ],
    "transfer:call-binds-positional-then-keyword": [
        ("by_keyword",
         'def f(a, b):\n    return a\n\nv = f(b=1, a="x")\n'),
        ("defaults_fill",
         "def f(a, b=2):\n    return b\n\nv = f(1)\n"),
        ("duplicate_argument",
         "def f(a):\n    return a\n\nv = f(1, a=2)\n"),
        ("unexpected_keyword",
         "def f(a):\n    return a\n\nv = f(a=1, c=2)\n"),
        ("positional_only_by_keyword",
         "def f(a, /):\n"
         "    return a\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    v = f(a=1)\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "transfer:call-constructs-instance": [
        ("init_runs",
         "class C:\n    def __init__(self, n):\n        self.n = n\n\n"
         'o = C("x")\nv = o.n\n'),
        ("init_arity_checked",
         "class C:\n    def __init__(self, n):\n        self.n = n\n\n"
         "o = C()\n"),
    ],
    "transfer:loop-fixpoint-widens": [
        ("type_changes_across_iterations",
         'v = 0\nfor i in range(3):\n    v = "x" if i else 1\n'),
        ("accumulates",
         "xs = []\nfor i in range(3):\n    xs.append(i)\nn = len(xs)\n"),
    ],
    "transfer:comprehension-scope": [
        ("target_does_not_leak",
         "i = \"outer\"\nxs = [j for j in range(3)]\nv = i\n"),
        ("failing_element_abandons_binding",
         'xs = [1]\nbefore = "kept"\nbefore = [x for x in xs][5]\n'),
    ],
    "transfer:boolop-shortcircuits": [
        ("right_not_evaluated",
         "xs = []\nv = xs and xs[0]\n"),
        ("or_right_not_evaluated",
         "xs = [1]\nv = xs or xs[5]\n"),
    ],
    "transfer:fstring-formats": [
        ("calls_format",
         'class C:\n    def __str__(self):\n        return "c"\n\n'
         'o = C()\ns = f"{o}"\n'),
    ],
    "transfer:generator-raises-at-consumption": [
        ("body_raise_surfaces_in_loop",
         "def g():\n    yield 1\n    raise ValueError(2)\n\n"
         "seen = []\nfor x in g():\n    seen.append(x)\n"),
        ("generator_raises_in_extend",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "xs = [0]\n"
         "r = 0\n"
         "try:\n"
         "    xs.extend(g())\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_raises_in_list",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", 1)\n"
         "    raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(g())\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_raises_in_membership",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", 1)\n"
         "    raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = 5 in g()\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_raises_in_unpacking",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", 1)\n"
         "    raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    a, b = g()\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_stopiteration_becomes_runtime_error",
         "def g():\n"
         "    yield 1\n"
         "    raise StopIteration()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(g())\n"
         "except RuntimeError:\n"
         "    r = \"caught\"\n"),
        ("generator_raise_keeps_extended_elements",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "xs = [0]\n"
         "try:\n"
         "    xs.extend(h())\n"
         "except E:\n"
         "    r = xs[-1]\n"),
        ("generator_raise_keeps_set_update",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "s = {1}\n"
         "try:\n"
         "    s.update(h())\n"
         "except E:\n"
         "    r = 0\n"
         "    for x in s:\n"
         "        r = x\n"),
        ("generator_raise_keeps_dict_update",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "d = {\"b\": 1}\n"
         "try:\n"
         "    d.update(p())\n"
         "except E:\n"
         "    r = d[\"a\"]\n"),
        ("generator_raise_keeps_difference_update",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "s = {1}\n"
         "r = 0\n"
         "try:\n"
         "    s.difference_update(g())\n"
         "except E:\n"
         "    try:\n"
         "        s.pop()\n"
         "    except KeyError:\n"
         "        r = \"caught\"\n"),
        ("generator_raises_through_iter_in_membership",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    b = 5 in C()\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_stopiteration_subclass_in_list",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(gs())\n"
         "except RuntimeError:\n"
         "    r = \"caught\"\n"),
        ("generator_stopiteration_subclass_in_for",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    for x in gs():\n"
         "        pass\n"
         "except RuntimeError:\n"
         "    r = \"caught\"\n"),
        ("generator_stopiteration_subclass_in_membership",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class S(StopIteration):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def h():\n"
         "    yield \"a\"\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def gs():\n"
         "    yield 1\n"
         "    raise S()\n"
         "\n"
         "\n"
         "class C:\n"
         "    def __iter__(self):\n"
         "        yield 1\n"
         "        raise E()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    b = 5 in gs()\n"
         "except RuntimeError:\n"
         "    r = \"caught\"\n"),
        ("generator_raises_through_yield_from",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "def outer():\n"
         "    yield from g()\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(outer())\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("generator_raises_through_send",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g():\n"
         "    yield 1\n"
         "    raise E()\n"
         "\n"
         "\n"
         "it = g()\n"
         "next(it)\n"
         "r = 0\n"
         "try:\n"
         "    it.send(None)\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("dict_from_generator_of_pairs",
         "def p():\n"
         "    yield (\"a\", \"s\")\n"
         "\n"
         "\n"
         "d = dict(p())\n"
         "r = d[\"a\"]\n"),
        ("generator_expression_of_pairs_in_dict",
         "def g():\n"
         "    yield (\"a\", \"s\")\n"
         "\n"
         "\n"
         "d = dict(x for x in g())\n"
         "r = d[\"a\"]\n"),
        ("generator_expression_raise_keeps_dict_update",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "def g2():\n"
         "    yield (\"a\", \"s\")\n"
         "    raise E()\n"
         "\n"
         "\n"
         "d = {\"a\": 0}\n"
         "r = 0\n"
         "try:\n"
         "    d.update(x for x in g2())\n"
         "except E:\n"
         "    r = d[\"a\"]\n"),
        ("filtered_list_comprehension_may_be_nonempty",
         "ys = [x for x in [1, 2] if x]\n"
         "r = ys.pop()\n"),
        ("filtered_set_comprehension_may_be_nonempty",
         "r = {x for x in [1, 2] if x}.pop()\n"),
        ("yield_from_non_iterable_raises",
         "def outer():\n"
         "    yield from 5\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(outer())\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
    ],
    "transfer:iteration-keys-changed": [
        ("key_added_in_loop",
         "d = {\"a\": 1}\n"
         "for k in d:\n"
         "    d[\"b\"] = 2\n"),
        ("element_removed_in_loop",
         "s = {1, 2}\n"
         "for x in s:\n"
         "    s.discard(x)\n"),
        ("key_added_before_next",
         "d = {\"a\": 1}\n"
         "it = iter(d)\n"
         "d[\"z\"] = 1\n"
         "v = next(it)\n"),
    ],
    "transfer:attr-builtin-surface": [
        ("class_call_raises_user_error",
         "class MyError(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class A:\n"
         "    def __init__(self, x: int) -> None:\n"
         "        if x < 0:\n"
         "            raise MyError()\n"
         "\n"
         "\n"
         "a = A(1)\n"
         "try:\n"
         "    a.__class__(-1)\n"
         "    r = 2\n"
         "except MyError:\n"
         "    r = \"caught\"\n"),
        ("stop_iteration_value",
         "try:\n"
         "    raise StopIteration(5)\n"
         "except StopIteration as e:\n"
         "    v = e.value\n"),
        ("object_str_runs_user_repr",
         "class MyError(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class A:\n"
         "    def __repr__(self) -> str:\n"
         "        raise MyError()\n"
         "\n"
         "    def show(self) -> str:\n"
         "        return super().__str__()\n"
         "\n"
         "\n"
         "try:\n"
         "    s = A().show()\n"
         "    r = 2\n"
         "except MyError:\n"
         "    r = \"caught\"\n"),
        ("super_setattr_rejected",
         "class A:\n"
         "    def put(self) -> None:\n"
         "        super().__setattr__(\"y\", 2)\n"
         "\n"
         "\n"
         "A().put()\n",
         "rejected"),
    ],
    "transfer:call-instance-runs-dunder-call": [
        ("instance_call",
         "class S:\n"
         "    def __call__(self) -> int:\n"
         "        return 1\n"
         "\n"
         "\n"
         "s = S()\n"
         "r = s()\n"),
        ("instance_without_call",
         "class S:\n"
         "    pass\n"
         "\n"
         "\n"
         "s = S()\n"
         "r = s()\n"),
    ],
    "transfer:call-method-through-class": [
        ("method_through_class",
         "class A:\n"
         "    def __init__(self) -> None:\n"
         "        self.m = 5\n"
         "\n"
         "    def m(self) -> int:\n"
         "        return 0\n"
         "\n"
         "\n"
         "a = A()\n"
         "r = A.m(a)\n"
         "s = a.m + 1\n"),
        ("method_through_class_field",
         "class A:\n"
         "    def __init__(self) -> None:\n"
         "        self.x = 1\n"
         "\n"
         "\n"
         "a = A()\n"
         "r = A.x(a)\n"),
        ("method_through_class_property",
         "class A:\n"
         "    def __init__(self) -> None:\n"
         "        self.v = 1\n"
         "\n"
         "    @property\n"
         "    def p(self) -> int:\n"
         "        return self.v\n"
         "\n"
         "\n"
         "a = A()\n"
         "r = 0\n"
         "try:\n"
         "    A.p(a)\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("method_through_class_name",
         "class A:\n"
         "    pass\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    A.__name__()\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("method_through_class_mro",
         "class A:\n"
         "    pass\n"
         "\n"
         "\n"
         "r = A.mro()\n"),
        ("method_through_class_class",
         "class A:\n"
         "    pass\n"
         "\n"
         "\n"
         "a = A()\n"
         "r = A.__class__(a)\n"),
        ("exception_method_through_class",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "e = E(\"x\")\n"
         "E.add_note(e, \"n\")\n"
         "r = 1\n"),
        ("exception_method_through_class_runs",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "e = E(\"x\")\n"
         "r = 0\n"
         "try:\n"
         "    E.with_traceback(e, None)\n"
         "    r = \"ran\"\n"
         "except AttributeError:\n"
         "    r = 2\n"),
        ("builtin_exception_method_through_class",
         "e = ValueError(\"x\")\n"
         "r = ValueError.with_traceback(e, None)\n"),
        ("method_overrides_base_property",
         "class A:\n"
         "    def __init__(self) -> None:\n"
         "        self.v = 1\n"
         "\n"
         "    @property\n"
         "    def m(self) -> int:\n"
         "        return self.v\n"
         "\n"
         "\n"
         "class B(A):\n"
         "    def m(self) -> str:\n"
         "        return \"b\"\n"
         "\n"
         "\n"
         "b = B()\n"
         "r = B.m(b)\n"),
    ],
    "transfer:call-method-through-builtin-type": [
        ("builtin_type_join",
         "xs = [\"a\", \"b\"]\n"
         "r = str.join(\", \", xs)\n"),
        ("builtin_type_wrong_receiver",
         "r = 0\n"
         "try:\n"
         "    str.join(1, [\"a\"])\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("builtin_type_no_instance",
         "r = 0\n"
         "try:\n"
         "    str.upper()\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("builtin_type_missing_method",
         "r = 0\n"
         "try:\n"
         "    str.nope(\"a\")\n"
         "except AttributeError:\n"
         "    r = \"caught\"\n"),
        ("builtin_type_class_method",
         "d = dict.fromkeys([\"a\"])\n"
         "r = len(d)\n"),
        ("builtin_type_mro",
         "r = str.mro()\n"),
        ("builtin_type_sort_raises",
         "class E(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "class K:\n"
         "    def __lt__(self, other: \"K\") -> bool:\n"
         "        raise E()\n"
         "\n"
         "\n"
         "xs = [K(), K()]\n"
         "r = 0\n"
         "try:\n"
         "    list.sort(xs)\n"
         "except E:\n"
         "    r = \"caught\"\n"),
        ("builtin_type_sort_key_object",
         "class S:\n"
         "    def __init__(self) -> None:\n"
         "        self.n = 0\n"
         "\n"
         "    def __call__(self, x: int) -> int:\n"
         "        self.n = \"called\"\n"
         "        return x\n"
         "\n"
         "\n"
         "s = S()\n"
         "xs = [2, 1]\n"
         "list.sort(xs, key=s)\n"
         "r = s.n\n"),
        ("typeddict_method_through_class",
         "from typing import TypedDict\n"
         "\n"
         "\n"
         "class TD(TypedDict):\n"
         "    a: int\n"
         "\n"
         "\n"
         "d: TD = {\"a\": 1}\n"
         "r = TD.get(d, \"a\")\n"),
        ("builtin_type_name_called",
         "r = 0\n"
         "try:\n"
         "    str.__name__()\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("typeddict_name_called",
         "from typing import TypedDict\n"
         "\n"
         "\n"
         "class TD(TypedDict):\n"
         "    a: int\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    TD.__name__()\n"
         "except TypeError:\n"
         "    r = \"caught\"\n"),
        ("bool_method_on_int",
         "r = True.__class__.bit_length(5)\n"),
    ],
    "transfer:call-keeps-caller-objects": [
        ("call_allocating_twice_keeps_first",
         "def mk(v):\n"
         "    return [v]\n"
         "\n"
         "\n"
         "a = mk(1)\n"
         "b = mk(\"s\")\n"
         "c = a[0]\n"),
        ("nested_call_allocating_twice_keeps_first",
         "def mk(v):\n"
         "    return [v]\n"
         "\n"
         "\n"
         "def mk2(v):\n"
         "    return mk(v)\n"
         "\n"
         "\n"
         "a = mk2(1)\n"
         "b = mk2(\"s\")\n"
         "c = a[0]\n"),
        ("argument_in_flight_keeps_its_object",
         "def mk(v):\n"
         "    return [v]\n"
         "\n"
         "\n"
         "def first(p, q):\n"
         "    return p[0]\n"
         "\n"
         "\n"
         "r = first(mk(1), mk(\"s\"))\n"),
        ("list_element_in_flight_keeps_its_object",
         "def mk(v):\n"
         "    return [v]\n"
         "\n"
         "\n"
         "xs = [mk(1), mk(\"s\")]\n"
         "a = xs[0][0]\n"),
        ("receiver_in_flight_keeps_its_object",
         "class A:\n"
         "    def __init__(self, v) -> None:\n"
         "        self.v = v\n"
         "\n"
         "    def other(self, o):\n"
         "        return self.v\n"
         "\n"
         "\n"
         "def mk(v):\n"
         "    return A(v)\n"
         "\n"
         "\n"
         "r = mk(1).other(mk(\"s\"))\n"),
        ("loop_call_keeps_earlier_object",
         "def mk(v):\n"
         "    return [v]\n"
         "\n"
         "\n"
         "xs = [1, \"s\"]\n"
         "first = None\n"
         "for v in xs:\n"
         "    o = mk(v)\n"
         "    if first is None:\n"
         "        first = o\n"
         "c = first[0]\n"),
    ],
    "transfer:dict-store-through-key": [
        ("store_through_key_replaces_literal",
         "k = \"a\" if len([1]) < 5 else \"b\"\n"
         "d = {\"a\": 1}\n"
         "d[k] = \"x\"\n"
         "r = d[\"a\"]\n"),
        ("literal_with_later_key_replaces_literal",
         "k = \"a\" if len([1]) < 5 else \"b\"\n"
         "d = {\"a\": 1, k: \"x\"}\n"
         "r = d[\"a\"]\n"),
    ],
    "transfer:call-depth": [
        ("deep_chain_raises_recursion", DEEP_CHAIN),
        ("generator_chain_recursion_gap",
         "# A known gap, pinned: CPython 3.12 raises RecursionError in list(s), because s is a chain\n"
         "# of 2000 generators, so r ends as \"s\". PyLate v0 does not model that RecursionError, so it\n"
         "# claims r is an int; the expected problem below is that gap. The admission pass rejects\n"
         "# generators (rule \"generator\"), so no admitted program reaches it.\n"
         "def g(src):\n"
         "    for x in src:\n"
         "        yield x\n"
         "\n"
         "\n"
         "s = [1]\n"
         "for i in range(2000):\n"
         "    s = g(s)\n"
         "r = 0\n"
         "try:\n"
         "    v = list(s)\n"
         "except RecursionError:\n"
         "    r = \"s\"\n",
         "gap",
         None,
         ["`r` is a str at runtime; analyzer claims ['int']"]),
    ],
}


#: builtin rule key -> cases, for the rules whose cases aren't uniform enough to generate, e.g. a
#: model fix that one probe pins.
BUILTINS: dict[str, list[tuple]] = {
    # `list(v)`, `tuple(v)` and `xs.extend(v)` ask a user object for its length first
    # (`PyObject_LengthHint`): its `__len__`, or else its `__length_hint__`.
    "list": [
        # `S.__iter__` gives `R`, whose `__next__` runs, and `R.__iter__`, which gives `Q`, doesn't.
        ("runs_the_returned_iterator",
         "class Box:\n"
         "    def __init__(self):\n"
         "        self.ran = 0\n"
         "        self.asked = 0\n"
         "\n"
         "\n"
         "class Q:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = \"q\"\n"
         "        return \"q\"\n"
         "\n"
         "\n"
         "class R:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return Q(self.b)\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = 1\n"
         "        return \"r\"\n"
         "\n"
         "    def __len__(self):\n"
         "        self.b.asked = \"r\"\n"
         "        return 1\n"
         "\n"
         "\n"
         "class S:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "\n"
         "    def __iter__(self):\n"
         "        return R(self.b)\n"
         "\n"
         "\n"
         "b = Box()\n"
         "v = list(S(b))\n"
         "w = b.ran\n"),
        ("length_hint_raises",
         "class S:\n"
         "    def __iter__(self):\n"
         "        return iter([])\n"
         "\n"
         "    def __len__(self):\n"
         "        return 1 // 0\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    xs = list(S())\n"
         "    r = \"listed\"\n"
         "except ZeroDivisionError:\n"
         "    v = r\n"),
        ("length_hint_mutates",
         "class S:\n"
         "    def __init__(self, d):\n"
         "        self.d = d\n"
         "\n"
         "    def __iter__(self):\n"
         "        return iter([])\n"
         "\n"
         "    def __len__(self):\n"
         "        self.d[\"n\"] = 1\n"
         "        return 0\n"
         "\n"
         "\n"
         "d = {\"a\": 1}\n"
         "xs = list(S(d))\n"
         "v = d[\"n\"]\n"),
        ("length_hint_type_error_swallowed",
         "class S:\n"
         "    def __iter__(self):\n"
         "        return iter([1])\n"
         "\n"
         "    def __len__(self):\n"
         "        raise TypeError(\"no length\")\n"
         "\n"
         "\n"
         "v = list(S())\n"),
        ("length_hint_negative_raises",
         "class S:\n"
         "    def __iter__(self):\n"
         "        return iter([1])\n"
         "\n"
         "    def __len__(self):\n"
         "        return -1\n"
         "\n"
         "\n"
         "r = 0\n"
         "try:\n"
         "    v = list(S())\n"
         "except ValueError:\n"
         "    r = \"negative\"\n"),
        ("length_hint_method",
         "class S:\n"
         "    def __init__(self):\n"
         "        self.asked = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return iter([1])\n"
         "\n"
         "    def __length_hint__(self):\n"
         "        self.asked = 1\n"
         "        return 1\n"
         "\n"
         "\n"
         "s = S()\n"
         "v = list(s)\n"
         "w = s.asked\n"),
        # Each `__next__` call gives its own object: a write through `xs[0]` doesn't reach `xs[1]`.
        ("distinct_elements_of_a_program_iterator",
         "class Box:\n"
         "    def __init__(self, v):\n"
         "        self.v = v\n"
         "\n"
         "\n"
         "class R:\n"
         "    def __init__(self):\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 2:\n"
         "            raise StopIteration\n"
         "        self.i = self.i + 1\n"
         "        return Box(self.i)\n"
         "\n"
         "\n"
         "xs = list(R())\n"
         "xs[0].v = True\n"
         "w = xs[1].v\n"),
        # The elements of `list(v)` are what the program iterator's `__next__` gave.
        ("elements_of_a_program_iterator",
         "class R:\n"
         "    def __init__(self):\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        return \"r\"\n"
         "\n"
         "\n"
         "v = list(R())\n"
         "w = v[0]\n"),
    ],
    "tuple": [
        ("runs_the_returned_iterator",
         "class Box:\n"
         "    def __init__(self):\n"
         "        self.ran = 0\n"
         "        self.asked = 0\n"
         "\n"
         "\n"
         "class Q:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = \"q\"\n"
         "        return \"q\"\n"
         "\n"
         "\n"
         "class R:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return Q(self.b)\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = 1\n"
         "        return \"r\"\n"
         "\n"
         "    def __len__(self):\n"
         "        self.b.asked = \"r\"\n"
         "        return 1\n"
         "\n"
         "\n"
         "class S:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "\n"
         "    def __iter__(self):\n"
         "        return R(self.b)\n"
         "\n"
         "\n"
         "b = Box()\n"
         "v = tuple(S(b))\n"
         "w = b.ran\n"),
        ("length_hint_mutates",
         "class S:\n"
         "    def __init__(self):\n"
         "        self.asked = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return iter([1])\n"
         "\n"
         "    def __len__(self):\n"
         "        self.asked = 1\n"
         "        return 1\n"
         "\n"
         "\n"
         "s = S()\n"
         "v = tuple(s)\n"
         "w = s.asked\n"),
    ],
    "list.extend": [
        ("runs_the_returned_iterator",
         "class Box:\n"
         "    def __init__(self):\n"
         "        self.ran = 0\n"
         "        self.asked = 0\n"
         "\n"
         "\n"
         "class Q:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = \"q\"\n"
         "        return \"q\"\n"
         "\n"
         "\n"
         "class R:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return Q(self.b)\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = 1\n"
         "        return \"r\"\n"
         "\n"
         "    def __len__(self):\n"
         "        self.b.asked = \"r\"\n"
         "        return 1\n"
         "\n"
         "\n"
         "class S:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "\n"
         "    def __iter__(self):\n"
         "        return R(self.b)\n"
         "\n"
         "\n"
         "b = Box()\n"
         "v = [0]\n"
         "v.extend(S(b))\n"
         "w = b.ran\n"),
        ("length_hint_mutates",
         "class S:\n"
         "    def __init__(self):\n"
         "        self.asked = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return iter([1])\n"
         "\n"
         "    def __len__(self):\n"
         "        self.asked = 1\n"
         "        return 1\n"
         "\n"
         "\n"
         "s = S()\n"
         "xs = [0]\n"
         "xs.extend(s)\n"
         "w = s.asked\n"),
    ],
    "dict": [
        ("keywords_are_keys",
         "d = dict(a=2)\n"
         "r = d[\"a\"]\n"),
        ("keywords_after_mapping",
         "d = dict({\"a\": 1}, b=\"s\")\n"
         "r = d[\"b\"]\n"),
        ("keywords_into_weak_mapping",
         "ds = [{\"a\": 1}, {\"a\": 2}]\n"
         "d = dict(ds[0], b=\"s\")\n"
         "r = d[\"b\"]\n"),
    ],
    "isinstance": [
        ("object_accepts_program_objects",
         "class A:\n"
         "    pass\n"
         "\n"
         "\n"
         "a = A()\n"
         "r = 0\n"
         "if isinstance(a, object):\n"
         "    r = \"s\"\n"),
        ("exception_accepts_program_subclasses",
         "class AppError(Exception):\n"
         "    pass\n"
         "\n"
         "\n"
         "e = AppError()\n"
         "r = 0\n"
         "if isinstance(e, Exception):\n"
         "    r = \"s\"\n"),
        ("object_accepts_bytes",
         "b = \"x\".encode()\n"
         "r = 0\n"
         "if isinstance(b, object):\n"
         "    r = \"s\"\n"),
        ("alias_in_tuple_of_classes",
         "class K:\n"
         "    pass\n"
         "\n"
         "\n"
         "class J:\n"
         "    pass\n"
         "\n"
         "\n"
         "K2 = K\n"
         "k = K()\n"
         "r = 0\n"
         "if isinstance(k, (J, K2)):\n"
         "    r = \"s\"\n"),
    ],
    "list.pop": [
        ("second_pop_raises",
         "xs = [1]\n"
         "a = xs.pop()\n"
         "r = 0\n"
         "try:\n"
         "    b = xs.pop()\n"
         "except IndexError:\n"
         "    r = \"s\"\n"),
        ("list_pop_weak_twice",
         "ls = [[1], [2]]\n"
         "xs = ls[0]\n"
         "a = xs.pop()\n"
         "r = 0\n"
         "try:\n"
         "    b = xs.pop()\n"
         "except IndexError:\n"
         "    r = \"s\"\n"),
    ],
    "set.discard": [
        ("discard_may_empty",
         "s = {1}\n"
         "s.discard(1)\n"
         "r = 0\n"
         "try:\n"
         "    x = s.pop()\n"
         "except KeyError:\n"
         "    r = \"s\"\n"),
        ("set_discard_weak_may_empty",
         "ss = [{1}, {1}]\n"
         "s = ss[0]\n"
         "s.discard(1)\n"
         "r = 0\n"
         "try:\n"
         "    w = s.pop()\n"
         "except KeyError:\n"
         "    r = \"s\"\n"),
    ],
    "set": [
        ("frozen_dataclass_list_field_set_call",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "r = 0\n"
         "try:\n"
         "    s = set([p])\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
        ("keys_view_in_set_call",
         "d = {\"a\": 1}\n"
         "k = d.keys()\n"
         "r = 0\n"
         "try:\n"
         "    s = set([k])\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "set.add": [
        ("frozen_dataclass_list_field_set_add",
         "from dataclasses import dataclass\n"
         "\n"
         "\n"
         "@dataclass(frozen=True)\n"
         "class P:\n"
         "    x: list\n"
         "\n"
         "\n"
         "p = P([1])\n"
         "s = set()\n"
         "r = 0\n"
         "try:\n"
         "    s.add(p)\n"
         "except TypeError:\n"
         "    r = \"s\"\n"),
    ],
    "dict.popitem": [
        ("popitem_on_weak_receiver",
         "ds = [{\"a\": 1}, {\"b\": 2}]\n"
         "d = ds[0]\n"
         "v = d.popitem()\n"
         "r = 0\n"
         "try:\n"
         "    w = d.popitem()\n"
         "except KeyError:\n"
         "    r = \"s\"\n"),
    ],
    "list.remove": [
        ("list_remove_may_empty",
         "xs = [1]\n"
         "xs.remove(1)\n"
         "r = 0\n"
         "try:\n"
         "    x = xs.pop()\n"
         "except IndexError:\n"
         "    r = \"s\"\n"),
        ("list_remove_weak_may_empty",
         "ls = [[1], [1]]\n"
         "xs = ls[0]\n"
         "xs.remove(1)\n"
         "r = 0\n"
         "try:\n"
         "    w = xs.pop()\n"
         "except IndexError:\n"
         "    r = \"s\"\n"),
    ],
    "set.remove": [
        ("set_remove_may_empty",
         "s = {1}\n"
         "s.remove(1)\n"
         "r = 0\n"
         "try:\n"
         "    x = s.pop()\n"
         "except KeyError:\n"
         "    r = \"s\"\n"),
    ],
    "set.pop": [
        ("set_pop_twice",
         "s = {1}\n"
         "a = s.pop()\n"
         "r = 0\n"
         "try:\n"
         "    b = s.pop()\n"
         "except KeyError:\n"
         "    r = \"s\"\n"),
    ],
    "str": [
        ("str_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    s = str(x)\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
        ("str_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    s = str(n)\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
        ("str_of_unknown_int_in_handler",
         "n = 1\n"
         "for i in range(5000):\n"
         "    n = n * 10\n"
         "d = {\"a\": 1}\n"
         "r = 0\n"
         "try:\n"
         "    a = str(n)\n"
         "    b = d[\"k\"]\n"
         "except Exception:\n"
         "    r = len(a)\n"),
    ],
    "print": [
        ("print_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    print(x)\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
        ("print_of_huge_int",
         "n = 10 ** 5000\n"
         "r = 0\n"
         "try:\n"
         "    print(n)\n"
         "except ValueError:\n"
         "    r = \"s\"\n"),
    ],
    "repr": [
        ("repr_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    s = repr(x)\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
    ],
    "len": [
        ("len_of_huge_range",
         "n = 10 ** 400\n"
         "r = 0\n"
         "try:\n"
         "    k = len(range(n))\n"
         "except OverflowError:\n"
         "    r = \"s\"\n"),
    ],
    "list.insert": [
        ("insert_at_huge_index",
         "n = 10 ** 400\n"
         "r = 0\n"
         "try:\n"
         "    xs = [1]; xs.insert(n, 2)\n"
         "except OverflowError:\n"
         "    r = \"s\"\n"),
    ],
    # `"".join(v)` gets the iterator `R`, calls `R.__iter__`, which gives `Q`, asks `R` for its
    # length, and runs `Q`.
    # `set.union` and `set.update` take the elements that a program iterator's `__next__` gives.
    "set.union": [
        ("elements_of_a_program_iterator",
         "class RS:\n"
         "    def __init__(self):\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        return \"r\"\n"
         "\n"
         "\n"
         "u = set().union(RS(), [3])\n"
         "w = u.pop()\n"),
    ],
    "set.update": [
        ("elements_of_a_program_iterator",
         "class RS:\n"
         "    def __init__(self):\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        return \"r\"\n"
         "\n"
         "\n"
         "s = set()\n"
         "s.update(RS())\n"
         "w = s.pop()\n"),
    ],
    "str.join": [
        ("asks_the_first_iterator_and_runs_the_second",
         "class Box:\n"
         "    def __init__(self):\n"
         "        self.ran = 0\n"
         "        self.asked = 0\n"
         "\n"
         "\n"
         "class Q:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return self\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = \"q\"\n"
         "        return \"q\"\n"
         "\n"
         "\n"
         "class R:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "        self.i = 0\n"
         "\n"
         "    def __iter__(self):\n"
         "        return Q(self.b)\n"
         "\n"
         "    def __next__(self):\n"
         "        if self.i == 1:\n"
         "            raise StopIteration\n"
         "        self.i = 1\n"
         "        self.b.ran = 1\n"
         "        return \"r\"\n"
         "\n"
         "    def __len__(self):\n"
         "        self.b.asked = \"r\"\n"
         "        return 1\n"
         "\n"
         "\n"
         "class S:\n"
         "    def __init__(self, b):\n"
         "        self.b = b\n"
         "\n"
         "    def __iter__(self):\n"
         "        return R(self.b)\n"
         "\n"
         "\n"
         "b = Box()\n"
         "v = \"\".join(S(b))\n"
         "w = b.ran\n"
         "x = b.asked\n"),
    ],
    "str.rsplit": [
        ("call_s_rsplit_maxsplit_1",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.rsplit(maxsplit=1)\n"
         "r = 1\n"),
    ],
    "str.encode": [
        ("call_s_encode_errors_strict",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode(errors=\"strict\")\n"
         "r = 1\n"),
        ("call_s_encode_encoding_utf_8",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode(encoding=\"utf-8\")\n"
         "r = 1\n"),
    ],
    "bytes.decode": [
        ("call_s_encode_decode_encoding_utf_8",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode().decode(encoding=\"utf-8\")\n"
         "r = 1\n"),
    ],
    "bytes.hex": [
        ("call_s_encode_hex_sep",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode().hex(sep=\":\")\n"
         "r = 1\n"),
    ],
    "bytes.split": [
        ("call_s_encode_split_maxsplit_1",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode().split(maxsplit=1)\n"
         "r = 1\n"),
    ],
    "bytes.splitlines": [
        ("call_s_encode_splitlines_keepends_true",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.encode().splitlines(keepends=True)\n"
         "r = 1\n"),
    ],
    "str.splitlines": [
        ("call_s_splitlines_keepends_true",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.splitlines(keepends=True)\n"
         "r = 1\n"),
    ],
    "str.expandtabs": [
        ("call_s_expandtabs_tabsize_4",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.expandtabs(tabsize=4)\n"
         "r = 1\n"),
    ],
    "str.split": [
        ("call_s_split_maxsplit_1",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.split(maxsplit=1)\n"
         "r = 1\n"),
        ("call_s_split_sep",
         "xs = [3, 1, 2]\n"
         "d = {\"a\": 1}\n"
         "s = \"a b c\"\n"
         "v = s.split(sep=\" \")\n"
         "r = 1\n"),
    ],
    "str.format": [
        ("format_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    v = \"{}\".format(x)\n"
         "    r = 1\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
    ],
    "str.format_map": [
        ("format_map_of_deeply_nested_list",
         "x = []\n"
         "for i in range(100000):\n"
         "    x = [x]\n"
         "r = 0\n"
         "try:\n"
         "    v = \"{a}\".format_map({\"a\": x})\n"
         "    r = 1\n"
         "except RecursionError:\n"
         "    r = \"s\"\n"),
    ],
}


#: Cases from the final review: a raise that PyLate v0 missed for one value or in one call
#: context, and an annotated target whose parts weren't evaluated. Each entry is (rule, name,
#: source), added to the table that has the rule.
FINAL_REVIEW = [
    ("expr:binop", "percent_two_args_of_int",
     "r = 0\n"
     "try:\n"
     "    v = \"%s %s\" % 1\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:binop", "percent_star_of_int",
     "r = 0\n"
     "try:\n"
     "    v = \"%*d\" % 5\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:subscr", "dict_read_unhashable_key",
     "d = {1: 2}\n"
     "r = 0\n"
     "try:\n"
     "    v = d[[1]]\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:cmp", "keys_view_membership_unhashable",
     "r = 0\n"
     "try:\n"
     "    v = [1] in {\"a\": 1}.keys()\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:cmp", "set_probe_in_set",
     "s = set()\n"
     "v = s in {1}\n"),
    ("expr:cmp", "set_lt_keys_view",
     "v = {1} < {\"a\": 1}.keys()\n"),
    ("expr:cmp", "bytes_ordering",
     "v = \"a\".encode() < \"b\".encode()\n"),
    ("expr:call", "int_property_called",
     "r = 0\n"
     "try:\n"
     "    v = (5).real()\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:call", "range_property_called",
     "r = 0\n"
     "try:\n"
     "    v = range(3).start()\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:attr", "keys_view_unknown_attribute",
     "r = 0\n"
     "try:\n"
     "    v = {\"a\": 1}.keys().real\n"
     "    r = 1\n"
     "except AttributeError:\n"
     "    r = \"s\"\n"),
    ("expr:call", "keys_view_isdisjoint",
     "v = {\"a\": 1}.keys().isdisjoint([])\n"),
    ("dict", "dict_from_keys_view",
     "r = 0\n"
     "try:\n"
     "    v = dict({\"a\": 1}.keys())\n"
     "    r = 1\n"
     "except ValueError:\n"
     "    r = \"s\"\n"),
    ("dict", "dict_from_values_view",
     "r = 0\n"
     "try:\n"
     "    v = dict({\"a\": 1}.values())\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("isinstance", "isinstance_tuple_of_non_types",
     "r = 0\n"
     "try:\n"
     "    v = isinstance(1, (1,))\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("dict.fromkeys", "fromkeys_unhashable",
     "r = 0\n"
     "try:\n"
     "    v = dict.fromkeys([[1]])\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("expr:binop", "complex_plus_huge_int",
     "z = (-1.0) ** 0.5\n"
     "n = 10 ** 400\n"
     "r = 0\n"
     "if isinstance(z, complex):\n"
     "    try:\n"
     "        v = z + n\n"
     "        r = 1\n"
     "    except OverflowError:\n"
     "        r = \"s\"\n"),
    ("expr:subscr", "index_through_dunder",
     "class I:\n"
     "    def __index__(self):\n"
     "        return 0\n"
     "\n"
     "\n"
     "v = [1][I()]\n"),
    ("transfer:call-constructs-instance", "exception_subclass_keyword",
     "class E(AttributeError):\n"
     "    pass\n"
     "\n"
     "\n"
     "e = E(\"m\", name=\"x\")\n"),
    ("expr:call", "per_context_u2",
     "class K:\n"
     "    def real(self):\n"
     "        raise TypeError(\"t\")\n"
     "\n"
     "\n"
     "def g(x, d):\n"
     "    try:\n"
     "        x.real()\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(K(), [1])\n"
     "g(5, {\"a\": 1})\n"),
    ("expr:binop", "per_context_u5",
     "class K:\n"
     "    def __add__(self, other):\n"
     "        raise OverflowError(\"o\")\n"
     "\n"
     "\n"
     "def g(x, n, d):\n"
     "    try:\n"
     "        x + n\n"
     "    except OverflowError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(K(), 1, [1])\n"
     "z = (-1.0) ** 0.5\n"
     "if isinstance(z, complex):\n"
     "    g(z, 10 ** 400, {\"a\": 1})\n"),
    ("expr:binop", "per_context_u7",
     "def g(t, d):\n"
     "    try:\n"
     "        s = \"%d\" % t\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g((\"a\",), [1])\n"
     "g((1,), [1])\n"
     "g((), {\"a\": 1})\n"),
    ("expr:cmp", "per_context_u9",
     "def g(a, b, d):\n"
     "    r = a < b\n"
     "    for k in d:\n"
     "        d.clear()\n"
     "\n"
     "\n"
     "g({1}, {2}, [1])\n"
     "try:\n"
     "    g({1}, {\"a\": 1}.keys(), {\"a\": 1})\n"
     "except TypeError:\n"
     "    pass\n"),
    ("expr:binop", "per_context_u11",
     "def g(fmt, v, d):\n"
     "    try:\n"
     "        s = fmt % v\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(\"%d\", \"a\", [1])\n"
     "g(\"%s %s\", 1, {\"a\": 1})\n"),
    ("expr:cmp", "per_context_u12",
     "def g(x, v, d):\n"
     "    try:\n"
     "        r = x in v\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g([1], {\"a\": 1}, [1])\n"
     "g([1], {\"a\": 1}.keys(), {\"a\": 1})\n"),
    ("isinstance", "per_context_u15",
     "def g(c, d):\n"
     "    try:\n"
     "        e = isinstance(1, c)\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(1, [1])\n"
     "g((1,), {\"a\": 1})\n"),
    ("expr:subscr", "per_context_u16",
     "class I:\n"
     "    def __index__(self):\n"
     "        return 0\n"
     "\n"
     "\n"
     "def g(i, xs, d):\n"
     "    r = xs[i]\n"
     "    for k in d:\n"
     "        d.clear()\n"
     "\n"
     "\n"
     "r0 = range(I())\n"
     "g(0, [1], [1])\n"
     "try:\n"
     "    g(I(), [1], {\"a\": 1})\n"
     "except TypeError:\n"
     "    pass\n"),
    ("transfer:call-binds-positional-then-keyword", "per_context_u17",
     "class E(AttributeError):\n"
     "    pass\n"
     "\n"
     "\n"
     "class F:\n"
     "    def __init__(self, name):\n"
     "        self.name = name\n"
     "\n"
     "\n"
     "def g(c, d):\n"
     "    e = c(name=\"x\")\n"
     "    for k in d:\n"
     "        d.clear()\n"
     "\n"
     "\n"
     "g(F, [1])\n"
     "try:\n"
     "    g(E, {\"a\": 1})\n"
     "except TypeError:\n"
     "    pass\n"),
    ("expr:binop", "percent_empty_tuple_reaches_handler",
     "r = 0\n"
     "try:\n"
     "    v = \"%d\" % ()\n"
     "    r = 1\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("stmt:annAssign", "annotated_subscript_without_value_evaluates_parts",
     "d = {\"a\": 1}\n"
     "r = 0\n"
     "try:\n"
     "    d[len(1)]: int\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    ("stmt:annAssign", "annotated_attribute_without_value_evaluates_object",
     "r = 0\n"
     "try:\n"
     "    len(1).x: int\n"
     "except TypeError:\n"
     "    r = \"s\"\n"),
    # Round 2 of the final review: gaps in one call context, and key changes after an
    # allocation in the loop body.
    ("dict.fromkeys", "fromkeys_unhashable_key_in_one_context",
     "def g(ks, d):\n"
     "    try:\n"
     "        m = {}.fromkeys(ks)\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(1, [1])\n"
     "g([[1]], {\"a\": 1})\n"),
    ("str.find", "find_none_start_in_one_context",
     "def g(start, d):\n"
     "    n = \"ab\".find(\"a\", start)\n"
     "    for k in d:\n"
     "        d.clear()\n"
     "\n"
     "\n"
     "g(0, [1])\n"
     "g(None, {\"a\": 1})\n"),
    ("bytes.count", "bytes_count_str_in_one_context",
     "class K:\n"
     "    def count(self, s):\n"
     "        raise TypeError(\"t\")\n"
     "\n"
     "\n"
     "def g(b, s, d):\n"
     "    try:\n"
     "        n = b.count(s)\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(K(), 1, [1])\n"
     "g(\"ab\".encode(), \"a\", {\"a\": 1})\n"),
    ("dict.pop", "pop_unhashable_key_of_empty_dict",
     "def g(k, d):\n"
     "    v = {}.pop(k, 0)\n"
     "    for x in d:\n"
     "        d.clear()\n"
     "\n"
     "\n"
     "g(1, [1])\n"
     "g([1], {\"a\": 1})\n"),
    ("set.update", "set_update_after_allocation_in_loop",
     "s = {\"a\", \"b\"}\n"
     "for k in s:\n"
     "    s.update({\"z\"})\n"),
    ("target:subscript", "dict_store_after_allocation_in_loop",
     "d = {\"a\": 1, \"b\": 2}\n"
     "for k in d:\n"
     "    t = [k]\n"
     "    d[\"z\" + k] = 1\n"),
    # Round 3 of the final review: iteration over a value that can't be iterated, and the
    # OverflowError of a list of a huge range.
    ("stmt:for", "for_over_int_in_one_context",
     "class K:\n"
     "    def __iter__(self):\n"
     "        raise TypeError(\"t\")\n"
     "\n"
     "\n"
     "def g(v, d):\n"
     "    try:\n"
     "        for x in v:\n"
     "            pass\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g([1], [1])\n"
     "g(K(), [1])\n"
     "g(0, {\"a\": 1})\n"),
    ("stmt:for", "comprehension_over_int_in_one_context",
     "def g(v, d):\n"
     "    try:\n"
     "        r = [x for x in v]\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g([1], [1])\n"
     "g(0, {\"a\": 1})\n"),
    ("stmt:assign", "unpack_int_in_one_context",
     "def g(v, d):\n"
     "    try:\n"
     "        a, b = v\n"
     "    except TypeError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g([1, 2], [1])\n"
     "g(0, {\"a\": 1})\n"),
    ("list", "list_of_huge_range",
     "def f() -> None:\n"
     "    try:\n"
     "        r = list((range(10 ** 400)))\n"
     "        ok = 1\n"
     "    except OverflowError:\n"
     "        hit = 1\n"
     "\n"
     "\n"
     "def g() -> None:\n"
     "    v = range(10 ** 400)\n"
     "    try:\n"
     "        r = list(v)\n"
     "        ok = 1\n"
     "    except OverflowError:\n"
     "        hit = 1\n"
     "\n"
     "\n"
     "f()\n"
     "g()\n"),
    # Round 4 of the final review: list.extend over a huge range, and a store through an
    # index too large for a Py_ssize_t.
    ("list.extend", "extend_with_huge_range_in_one_context",
     "def g(n, src, d):\n"
     "    xs = []\n"
     "    try:\n"
     "        r = 1 // n\n"
     "        xs.extend(src)\n"
     "    except Exception:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g(0, [1], [1])\n"
     "g(1, range(10 ** 400), {\"a\": 1})\n"),
    ("target:subscript", "store_through_huge_index_in_one_context",
     "def g(v, d):\n"
     "    try:\n"
     "        v[10 ** 400] = 1\n"
     "    except IndexError:\n"
     "        for k in d:\n"
     "            d.clear()\n"
     "\n"
     "\n"
     "g({}, [1])\n"
     "g(\"ab\", {\"a\": 1})\n"),
]

#: Two lists built by `x = [x]` in a loop, two lists that each hold themselves, and two tuples
#: built by `u = (u,)` in a loop.
NESTED_LISTS = ("x = []\ny = []\nfor i in range(100000):\n    x = [x]\n    y = [y]\n")
SELF_LISTS = "x = []\nx.append(x)\ny = []\ny.append(y)\n"
#: A chain of frozen dataclass instances built by `n = N(n)`, whose generated `__hash__`
#: hashes the fields, so that hashing it recurses with no equal key.
FROZEN_CHAIN = ("from dataclasses import dataclass\n\n\n@dataclass(frozen=True)\nclass N:\n"
                "    nxt: object\n\n\nn = N(None)\nfor i in range(3000):\n    n = N(n)\n")
#: The same chain of instances of `M(N)`, which inherits the generated `__hash__`.
FROZEN_SUBCLASS_CHAIN = ("from dataclasses import dataclass\n\n\n@dataclass(frozen=True)\n"
                         "class N:\n    nxt: object\n\n\nclass M(N):\n    pass\n\n\n"
                         "n = M(None)\nfor i in range(3000):\n    n = M(n)\n")
NESTED_TUPLES = ("u = (0,)\nv = (0,)\nfor i in range(100000):\n    u = (u,)\n    v = (v,)\n")


def recursion_case(setup: str, statements: str) -> str:
    """`setup`, then `statements` in a try that catches RecursionError, so that `r` is a str
    exactly when they raise it."""
    body = "".join(f"    {line}\n" for line in statements.splitlines())
    return f"{setup}r = 0\ntry:\n{body}except RecursionError:\n    r = \"s\"\n"


#: Builtins that compare, hash or walk a value's elements recursively in C, so that a deep or
#: self-referencing value raises RecursionError with no Python frame: comparing an element with
#: `count`, `index`, `remove` and `in`, and comparing two keys of the same hash in a dict or set.
#: Each entry is (rule, name, source), added to the table that has the rule.
NESTING = [
    ("list.count", "count_of_deeply_nested_lists",
     recursion_case(NESTED_LISTS, "n = [x].count(y)")),
    ("list.count", "count_of_self_referencing_lists", recursion_case(SELF_LISTS, "n = x.count(y)")),
    ("list.index", "index_of_deeply_nested_lists",
     recursion_case(NESTED_LISTS, "n = [x].index(y)")),
    ("list.remove", "remove_of_deeply_nested_lists", recursion_case(NESTED_LISTS, "[x].remove(y)")),
    ("tuple.count", "count_of_deeply_nested_lists",
     recursion_case(NESTED_LISTS, "n = (x,).count(y)")),
    ("tuple.index", "index_of_deeply_nested_lists",
     recursion_case(NESTED_LISTS, "n = (x,).index(y)")),
    ("expr:cmp", "in_of_deeply_nested_lists", recursion_case(NESTED_LISTS, "b = y in [x]")),
    ("expr:cmp", "not_in_of_self_referencing_lists", recursion_case(SELF_LISTS, "b = y not in x")),
    ("expr:cmp", "in_set_of_deeply_nested_tuples", recursion_case(NESTED_TUPLES, "b = v in {u}")),
    ("set.add", "add_of_deeply_nested_tuple", recursion_case(NESTED_TUPLES, "s = {u}\ns.add(v)")),
    ("dict.get", "get_of_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "d = {u: 1}\ng = d.get(v)")),
    ("expr:setlit", "deeply_nested_tuple_elements", recursion_case(NESTED_TUPLES, "c = {u, v}")),
    ("expr:dictlit", "deeply_nested_tuple_keys", recursion_case(NESTED_TUPLES, "c = {u: 1, v: 2}")),
    ("set", "deeply_nested_tuple_elements", recursion_case(NESTED_TUPLES, "c = set([u, v])")),
    ("expr:subscr", "dict_read_of_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "d = {u: 1}\ng = d[v]")),
    ("stmt:assign", "dict_store_of_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "d = {u: 1}\nd[v] = 2")),
    ("list.index", "index_of_deeply_nested_tuple_in_shallow_list",
     recursion_case(NESTED_TUPLES, "n = [1].index(v)")),
    ("expr:subscr", "str_of_key_error_for_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "try:\n    g = {1: 1}[v]\nexcept KeyError as e:\n    s = str(e)")),
    ("dict.pop", "str_of_key_error_for_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "try:\n    g = {1: 1}.pop(v)\nexcept KeyError as e:\n    s = str(e)")),
    ("set.remove", "print_of_key_error_for_deeply_nested_tuple",
     recursion_case(NESTED_TUPLES, "try:\n    {1}.remove(v)\nexcept KeyError as e:\n    print(e)")),
    ("expr:binop", "set_union_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {u} | {v}")),
    ("expr:binop", "set_intersection_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {u} & {v}")),
    ("expr:binop", "set_difference_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {u} - {v}")),
    ("expr:binop", "set_symmetric_difference_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {u} ^ {v}")),
    ("expr:binop", "dict_union_of_deeply_nested_tuple_keys",
     recursion_case(NESTED_TUPLES, "c = {u: 1} | {v: 2}")),
    ("expr:binop", "keys_union_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {u: 1}.keys() | {v: 1}.keys()")),
    ("expr:binop", "items_union_of_deeply_nested_tuples",
     recursion_case(NESTED_TUPLES, "c = {1: u}.items() | {1: v}.items()")),
    ("expr:setlit", "frozen_dataclass_chain_element", recursion_case(FROZEN_CHAIN, "c = {n}")),
    ("expr:setlit", "frozen_dataclass_subclass_chain_element",
     recursion_case(FROZEN_SUBCLASS_CHAIN, "c = {n}")),
    ("expr:cmp", "frozen_dataclass_chain_in_empty_set",
     recursion_case(FROZEN_CHAIN, "b = n in set()")),
    ("stmt:assign", "dict_store_of_frozen_dataclass_chain",
     recursion_case(FROZEN_CHAIN, "d = {}\nd[n] = 1")),
    ("isinstance", "deeply_nested_classinfo",
     recursion_case("class C:\n    pass\n\n\nt = (C,)\nfor i in range(100000):\n    t = (t,)\n",
                    "b = isinstance(1, t)")),
]

#: A value of unknown type compared with None, a dict's key that a removal or a write may reach
#: through a key that may be any string, and a keyword that `update` may write to another dict. A
#: collection that changes while an iterator over it is live, in the loop over it or after `iter`;
#: an iterator that has given an element, or one of several that a step may have advanced; and a
#: list, tuple or set that `+`, `*` or `|` makes. A list holds each iterator, whose runtime type, e.g.
#: `list_iterator`, has no entry in the gate's table of types. Each entry is (rule, name, source),
#: added to the table that has the rule.
LATER_CHANGES = [
    ("expr:ifexp", "omitted_default_may_be_none",
     "def f(b=None):\n"
     "    return \"s\" if b is None else 1\n"
     "\n"
     "\n"
     "v = f()\n"),
    ("stmt:if", "omitted_default_may_be_none",
     "def f(b=None):\n"
     "    if b is not None:\n"
     "        return 1\n"
     "    return \"s\"\n"
     "\n"
     "\n"
     "v = f()\n"),
    ("dict.popitem", "popitem_may_remove_literal_key",
     "d = {\"a\": 1}\n"
     "d.popitem()\n"
     "v = d.get(\"a\")\n"),
    ("dict.pop", "computed_key_may_remove_literal_key",
     "d = {\"a\": 1}\n"
     "d.pop(\"A\".lower())\n"
     "v = d.get(\"a\")\n"),
    ("transfer:dict-update-keywords", "computed_key_may_replace_literal_key",
     "h = {\"a\": 1}\n"
     "h.update({\"A\".lower(): \"s\"})\n"
     "v = h[\"a\"]\n"),
    ("transfer:dict-update-keywords", "pair_with_computed_key",
     "h = {\"a\": 1}\n"
     "h.update([(\"A\".lower(), \"s\")])\n"
     "v = h[\"a\"]\n"),
    ("transfer:dict-update-keywords", "weak_receiver_keyword_may_lack_key",
     "ds = [{\"b\": 1}, {\"c\": 2}]\n"
     "d = ds[0]\n"
     "d.update(a=\"s\")\n"
     "e = ds[1]\n"
     "v = e.get(\"a\", 0)\n"),
    ("stmt:for", "body_appends_to_its_list",
     "xs = [1]\n"
     "n = 0\n"
     "for x in xs:\n"
     "    y = x\n"
     "    if n < 2:\n"
     "        xs.append(\"s\")\n"
     "    n = n + 1\n"),
    ("expr:call", "iterator_sees_later_append",
     "xs = [1]\n"
     "its = [iter(xs)]\n"
     "xs.append(\"s\")\n"
     "a = next(its[0])\n"
     "b = next(its[0])\n"),
    ("expr:call", "iterator_after_clear",
     "xs = [1]\n"
     "its = [iter(xs)]\n"
     "xs.clear()\n"
     "a = next(its[0], \"d\")\n"),
    ("expr:call", "iterator_over_empty_list_after_append",
     "xs = []\n"
     "its = [iter(xs)]\n"
     "xs.append(\"s\")\n"
     "a = next(its[0], 0)\n"),
    ("expr:cmp", "membership_takes_from_iterator",
     "xs = [1]\n"
     "its = [iter(xs)]\n"
     "b = 1 in its[0]\n"
     "v = next(its[0], \"d\")\n"),
    ("expr:call", "values_iterator_sees_later_write",
     "d = {\"a\": 1}\n"
     "its = [iter(d.values())]\n"
     "d[\"a\"] = \"s\"\n"
     "v = next(its[0])\n"),
    ("expr:call", "set_iterator_after_clear",
     "s = {1}\n"
     "its = [iter(s)]\n"
     "s.clear()\n"
     "v = next(its[0], \"d\")\n"),
    ("expr:call", "tuple_iterator_next_then_dict",
     "t = ((\"a\", 1), (\"b\", 2))\n"
     "its = [iter(t)]\n"
     "p = next(its[0])\n"
     "d = dict(its[0])\n"
     "v = d.get(\"b\", \"x\")\n"),
    ("expr:call", "next_through_one_of_two_iterators",
     "ps = ((\"a\", \"s\"),)\n"
     "its = [iter(ps), iter(ps)]\n"
     "next(its[0], None)\n"
     "d = {\"a\": 1}\n"
     "d.update(its[1])\n"
     "v = d[\"a\"]\n"),
    ("stmt:for", "tuple_iterator_break_then_update",
     "t = ((\"a\", 1), (\"b\", 2))\n"
     "its = [iter(t)]\n"
     "for q in its[0]:\n"
     "    break\n"
     "d = {}\n"
     "d.update(its[0])\n"
     "v = d.get(\"b\", \"x\")\n"),
    ("stmt:for", "update_from_the_loops_iterator",
     "ps = ((\"x\", 1), (\"a\", \"s\"))\n"
     "its = [iter(ps)]\n"
     "d = {\"a\": 1}\n"
     "for p in its[0]:\n"
     "    d.update(its[0])\n"
     "v = d[\"a\"]\n"),
    ("stmt:for", "loop_over_one_of_two_iterators_of_a_site",
     "ps = ((\"a\", \"s\"),)\n"
     "its = []\n"
     "for i in [0, 1]:\n"
     "    its.append(iter(ps))\n"
     "for p in its[0]:\n"
     "    pass\n"
     "d = {\"a\": 1}\n"
     "d.update(its[1])\n"
     "v = d[\"a\"]\n"),
    ("expr:binop", "concatenated_list_holds_pairs",
     "d = {\"a\": 1}\n"
     "d.update([(\"x\", 1)] + [(\"a\", \"s\")])\n"
     "v = d[\"a\"]\n"),
    ("expr:binop", "concatenated_with_empty_list",
     "ps = [(\"a\", \"s\")] + []\n"
     "d = dict(ps)\n"
     "v = d.get(\"a\", 0)\n"),
    ("expr:binop", "concatenated_tuple",
     "t = ((\"a\", \"s\"),) + ()\n"
     "d = dict(t)\n"
     "v = d.get(\"a\", 0)\n"),
    ("expr:binop", "set_union_holds_pairs",
     "c = {(\"a\", \"s\")} | {(\"b\", 1)}\n"
     "d = dict(c)\n"
     "v = d.get(\"a\", 0)\n"
     "w = v * 2\n"),
    ("expr:binop", "set_union_updates_a_dict",
     "c = {(\"a\", \"s\")} | {(\"b\", 1)}\n"
     "d = {\"a\": 1}\n"
     "d.update(c)\n"
     "v = d[\"a\"]\n"
     "w = v * 2\n"),
    ("expr:binop", "repeated_list",
     "ps = [(\"a\", \"s\")] * 2\n"
     "its = [iter(ps)]\n"
     "next(its[0])\n"
     "d = dict(its[0])\n"
     "v = d.get(\"a\", 0)\n"),
]

for _rule, _name, _source in FINAL_REVIEW + NESTING + LATER_CHANGES:
    _table = next((t for t in (SYNTAX, TRANSFERS, BUILTINS) if _rule in t), BUILTINS)
    _table.setdefault(_rule, []).append((_name, _source))

#: A builtin exception keeps its arguments in `args`, and formatting it formats them, so each form
#: raises RecursionError for a deeply nested argument, also when the exception is caught first.
#: Each entry is (rule, name, statements).
EXCEPTION_FORMATS = [
    ("str", "str_of_caught_exception_with_deep_argument", "s = str(e)"),
    ("repr", "repr_of_caught_exception_with_deep_argument", "s = repr(e)"),
    ("print", "print_of_caught_exception_with_deep_argument", "print(e)"),
    ("expr:fstr", "fstring_of_caught_exception_with_deep_argument", "s = f\"{e}\""),
    ("expr:binop", "percent_of_caught_exception_with_deep_argument", "s = \"%s\" % (e,)"),
    ("str.format", "format_of_caught_exception_with_deep_argument", "s = \"{}\".format(e)"),
]
for _rule, _name, _statement in EXCEPTION_FORMATS:
    _table = next((t for t in (SYNTAX, TRANSFERS, BUILTINS) if _rule in t), BUILTINS)
    _table.setdefault(_rule, []).append((_name, recursion_case(
        "x = []\nfor i in range(100000):\n    x = [x]\n",
        f"try:\n    raise ValueError(x)\nexcept ValueError as e:\n    {_statement}")))
BUILTINS.setdefault("str", []).append(("str_of_built_exception_with_deep_argument", recursion_case(
    "x = []\nfor i in range(100000):\n    x = [x]\n", "e = ValueError(x)\ns = str(e)")))


def build() -> list[dict]:
    cases: list[dict] = []
    for suffix, entries in sorted(BYTES.items()):
        for name, expression in entries:
            cases.append({
                "rule": f"bytes.{suffix}",
                "name": name,
                "source": BYTES_SETUP + f"r = {expression}\n",
            })
    for table in (SYNTAX, TRANSFERS, BUILTINS):
        for rule, entries in sorted(table.items()):
            for entry in entries:
                name, source = entry[0], entry[1]
                case = {"rule": rule, "name": name, "source": source}
                if len(entry) > 2 and entry[2] is not None:
                    case["expect"] = entry[2]
                if len(entry) > 3 and entry[3] is not None:
                    case["min_python"] = list(entry[3])
                if len(entry) > 4 and entry[4] is not None:
                    case["gap"] = list(entry[4])
                cases.append(case)
    return cases


def main() -> None:
    cases = build()
    with open(OUT, "w", encoding="utf-8") as handle:
        json.dump({"cases": cases}, handle, indent=1, sort_keys=True)
        handle.write("\n")
    rules = {case["rule"] for case in cases}
    print(f"{len(cases)} cases over {len(rules)} rules -> {OUT}")


if __name__ == "__main__":
    main()
