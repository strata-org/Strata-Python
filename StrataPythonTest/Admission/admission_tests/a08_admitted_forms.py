# Forms the name rules admit: Literal with constants, a signed one too, unsafe_hash=False, and
# @property.
from dataclasses import dataclass
from typing import Literal


def mode(m: Literal["r", -1, 2]) -> int:
    return 0


@dataclass(unsafe_hash=False, frozen=True)
class P:
    x: int

    @property
    def double(self) -> int:
        return self.x
