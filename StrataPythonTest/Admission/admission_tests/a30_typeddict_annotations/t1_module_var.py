# PyLate v0 applies a TypedDict annotation only to a root function's parameter. The
# typed-dict-shape rule of this module is unchecked, as in every module: PyLate v0's results are
# hints.
from typing import TypedDict


class M(TypedDict):
    a: int


m: M = {"a": 1}
m["b"] = 2
