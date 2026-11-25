# A field named mro, which the metaclass type binds: @dataclass takes type.mro as its default.
from dataclasses import dataclass


@dataclass(frozen=True)
class A:
    mro: int


a = A()
print(a.mro)
