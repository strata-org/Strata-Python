# An operation on a value of unknown type runs that value's own methods in CPython, e.g. its
# __eq__, __hash__ or __iter__, which may change the dict that the loop iterates.
from typing import Any

class C:
    def __init__(self) -> None:
        self.v = 1

    def get(self) -> int:
        return self.v


def f(x: Any) -> int:
    for v in x:
        pass
    return C().get() + 1


print(C().get())
