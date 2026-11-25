# FrozenInstanceError caught by its name and through its module.
import dataclasses
from dataclasses import dataclass, FrozenInstanceError


@dataclass(frozen=True)
class P:
    x: int


def f(p: P) -> str:
    try:
        p.x = 2
    except FrozenInstanceError:
        return "frozen"
    return "not"


def g(p: P) -> str:
    try:
        p.x = 3
    except dataclasses.FrozenInstanceError:
        return "frozen"
    return "not"


print(f(P(1)), g(P(1)))
