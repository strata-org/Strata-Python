# order=True with eq=False: CPython 3.12's @dataclass raises ValueError.
from dataclasses import dataclass


@dataclass(frozen=True, eq=False, order=True)
class A:
    x: int


a = A(1)
