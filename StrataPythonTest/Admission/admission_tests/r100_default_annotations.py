# Parameter defaults that aren't values that PyLate v0 builds for their annotations, as it reads
# them. PyLate v0 builds a root function's parameters from their annotations and ignores their
# defaults, so f() would get facts about a bool where CPython has the default, e.g. the int 0.
from typing import Literal, Optional


class K:
    pass


def f(a: int = "a", d: bool = 0, e: str = None, g: Optional[int] = "a",
      h: Literal["red"] = "blue", i: Literal[1] = True, k: K = None, l: list[int] = None,
      m: Literal[-1] = 1, *, n: int = "b") -> int:
    return 0


print(f())
