# A TypedDict's total= other than a literal True or False: CPython 3.12 takes its truth value
# when it creates the class, which runs B's __bool__ here.
from typing import TypedDict


class B:
    def __bool__(self) -> bool:
        print("user code in class creation")
        return False


class M(TypedDict, total=B()):
    a: int


def f() -> None:
    m: M = {}
    print(m)


f()
