# A root function's parameters, and the objects inside them, get locations of their own, so
# the analysis assumes that no two of them are the same object, and files the "param-alias"
# obligation: f(Box(d, d)) and g((d, d)) raise RuntimeError in CPython. h files none: a dict
# and a set are never one object. k files one: class C(A, B) exists.
from dataclasses import dataclass


@dataclass(frozen=True)
class Box:
    a: dict
    b: dict


def f(x: Box) -> int:
    for k in x.a:
        x.b["z"] = 1
    return 0


def g(p: tuple[dict, dict]) -> int:
    for k in p[0]:
        p[1]["z"] = 1
    return 0


def h(d: dict, s: set) -> int:
    return len(d) + len(s)


class A:
    pass


class B:
    pass


class C(A, B):
    pass


def k(a: A, b: B) -> int:
    return 0
