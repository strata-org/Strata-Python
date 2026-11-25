# A field named args in a dataclass that derives from Exception: @dataclass takes the descriptor
# BaseException.args as its default.
from dataclasses import dataclass


@dataclass(frozen=True)
class E(Exception):
    args: int


e = E()
print(e.args)
