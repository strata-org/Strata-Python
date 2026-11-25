# A typing member imported in a function is one too, and so is a name that a class body binds
# but a method doesn't see. A type expression that hands a typing member to user code, as
# k[List] calls K.__getitem__(List), uses it as a value, also where a class body's own binding
# hides a class or a builtin of the same name, a nested scope rebinds a name through nonlocal, or
# a decorator replaces a class.
import typing as t
from typing import List

c = len([]) > 0
if c:
    import typing as t


class K:
    def __getitem__(self, k: object) -> bool:
        return isinstance([], k)

    def __or__(self, k: object) -> bool:
        return isinstance([], k)


k = K()
V = k[List]
x: k[List] = 1
y: k | List = 1


def f(a: k[List]) -> bool:
    from typing import Dict
    import typing
    return isinstance([], Dict) or isinstance([], typing.Set)


class C:
    List = 1

    def m(self) -> bool:
        return isinstance([], List)


def g() -> None:
    global late
    from typing import Tuple as late


z = isinstance([], t.List)
w = isinstance([], late)


class Box:
    pass


class D:
    Box = K()
    int = K()
    x: Box[List] = 1

    def m(self, a: int[List]) -> Box[List]:
        return 1


def spoiled_by_function() -> None:
    from typing import Dict as Box

    def spoil() -> None:
        nonlocal Box
        Box = K()

    spoil()

    class E:
        x: Box[List] = 1


def spoiled_by_class() -> None:
    from typing import Dict as Box

    class Spoil:
        nonlocal Box
        Box = K()

    class E:
        x: Box[List] = 1


def to_k(c: object) -> K:
    return K()


@to_k
class Replaced:
    pass


r: Replaced[List] = 1
Alias = Replaced[List]
