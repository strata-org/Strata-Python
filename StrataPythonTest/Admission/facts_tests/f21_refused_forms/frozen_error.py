# FrozenInstanceError caught.
from dataclasses import dataclass, FrozenInstanceError


@dataclass(frozen=True)
class P:
    x: int


p = P(1)
try:
    p.x = 2
except FrozenInstanceError:
    n = 0
