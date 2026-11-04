# Ordinary code with only modelled names: functions, closures, classes, a dataclass, a TypedDict
# through an alias, annotations that are types.
from dataclasses import dataclass
from typing import Optional, TypedDict as TD


class Movie(TD):
    title: str
    year: "Year"


@dataclass(frozen=True)
class Point:
    x: int
    y: int

    def norm(self) -> int:
        return self.x + self.y


def counter(start: Optional[int] = None) -> int:
    n = 0

    def inc() -> int:
        nonlocal n
        n += 1
        return n

    return inc()


p = Point(1, 2)
if p.norm() > 0 and isinstance(p, object):
    print(len([1, 2]), str(p))
