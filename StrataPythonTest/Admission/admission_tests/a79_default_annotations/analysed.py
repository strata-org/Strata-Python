# Parameter defaults that are values that PyLate v0 builds for their annotations, as it reads
# them, in functions that it analyses: positional-only parameters, a called method, None for an
# optional alias of a class (which PyLate v0 reads as any value), a negative Literal value, and -0.
from typing import Annotated, Literal, Optional, Union


class C:
    def m(self, a: int = 1, b: str = "s") -> int:
        return a


KA = C


def f(a: int = 1, b: int = True, c: float = 1, d: float = -1.5, e: bool = True, g: str = "a",
      h: Optional[int] = None, i: Optional[int] = 3, j: int | None = None,
      k: Union[int, str] = "s", l: Literal["red", "blue"] = "red", m: Literal[1] = 1,
      n: Literal[-1] = -1, o: int = -0, p: object = 1, q: Optional[KA] = None, r: "int" = 2,
      s: Annotated[int, "m"] = 3, t: None = None, /, u: int = 4) -> int:
    return a + u


r = C().m()
