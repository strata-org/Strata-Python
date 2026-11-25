# A subscripted base is admitted only as dict[…], list[…] or set[…], or as List[T], Set[T] or
# Dict[K, V] whose arguments are program classes, builtins, None or subscripted builtin generics
# (computed-base). CPython 3.12 fails to create each of these classes but K, F and T: a program
# class or an exception class subscripted, a second subscript, also of an alias such as LI or DD,
# a wrong number of arguments, and an argument that typing refuses. The rules don't admit
# tuple[…], frozenset[…] and Tuple[…] yet.
from typing import Dict, List, Set, Tuple, Union
from dataclasses import FrozenInstanceError


class P:
    pass


Q = P
LI = List[int]
SI = Set[int]
DI = Dict[str, int]
DD = dict[str, int]


class K(tuple[int]):
    pass


class F(frozenset[int]):
    pass


class T(Tuple[int, int]):
    pass


class A(P[int]):
    pass


class B(Q[int] if len("a") == 1 else P):
    pass


class E(FrozenInstanceError[int]):
    pass


class C(tuple[int][int]):
    pass


class D(dict[str, int][int]):
    pass


class G(List[int][str]):
    pass


class H(Dict[int]):
    pass


class I(Dict[int, int, int]):
    pass


class J(List[int, str]):
    pass


class L(Set[P, P]):
    pass


class M(List[Union]):
    pass


class N(LI[str]):
    pass


class O(SI[str]):
    pass


class R(DI[str]):
    pass


class U(List[DD[int]]):
    pass
