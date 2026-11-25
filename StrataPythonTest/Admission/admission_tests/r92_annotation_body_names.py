# Annotations inside function bodies, which CPython 3.12 doesn't evaluate, read as specs: a name
# that nothing binds, a subscript of a plain class, a name that the function binds, a name bound
# twice, deleted or bound under an if, a name that only the class body around a method binds, a
# name imported inside the function, and an item target's annotation.
class K:
    pass


Twice = int
Twice = str

Gone = int
del Gone

if len("a") == 1:
    Cond = int


def f() -> int:
    x: undefined_name = 0
    y: K[int] = 0
    return x + y


def g() -> int:
    T = int
    a: T = 0
    b: Twice = 0
    c: Gone = 0
    d: Cond = 0
    return a + b + c + d


class C:
    Money = int

    def __init__(self, n: int) -> None:
        self.limit: Money = n
        self.m: missing = n


def h() -> int:
    from typing import List
    p: List[int] = []
    return len(p)


def items(d: dict[str, int]) -> None:
    d["k"]: missing = 1


print(f(), g(), C(1).limit, h())
