# Typing members in annotations, as modelled class bases, and in an alias that only annotations
# use, are admitted.
from dataclasses import dataclass
from typing import List, Optional, TypedDict

Vec = List[float]
Opt = List[float] | None
Ints = List[int]
Table = dict[str, List[int]]


class M(TypedDict):
    a: int


class L(List[int]):
    pass


def f(x: Optional[Vec], o: Opt, i: Ints, t: Table) -> List[int]:
    return [1]


class F:
    x: List[int]
    y: Optional[int]

    def m(self, a: List[int]) -> Optional[int]:
        return None


@dataclass(frozen=True)
class G:
    x: int


g: G | List[int] = [1]
y: Vec = [1.0]
z = f(None, None, [1], {})
