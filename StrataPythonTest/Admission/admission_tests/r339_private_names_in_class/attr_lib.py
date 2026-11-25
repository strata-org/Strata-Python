# The module that attr_dataclass.py and attr_function.py read: CPython reads attr_lib.__dc in
# class C as attr_lib._C__dc, the import of dataclass, and attr_lib.__f as attr_lib._C__f.
from dataclasses import dataclass as _C__dc


def __dc(k, eq, unsafe_hash):
    return k


def __f() -> int:
    return 1


def _C__f() -> str:
    return "a"
