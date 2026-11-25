# As in r312_root_inherited_typed_dict, with the parameter annotated list[B].
from typing import TypedDict


class A(TypedDict):
    x: int


class B(A):
    y: int


def run(bs: list[B]) -> int:
    for b in bs:
        for v in b.values():
            v.indices(3)
    return 0
