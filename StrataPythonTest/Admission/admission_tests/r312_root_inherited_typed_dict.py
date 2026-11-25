# A root function whose parameter is annotated with B, a subclass of the TypedDict A: outside code
# passes a dict, which may hold keys that B doesn't declare, whose values the annotation doesn't
# restrict. So the member rules reject v.indices, also through B's program base A, as an extra
# rejection: no value that outside code passes has indices (docs/PythonToDyn.md §6.10, Outside
# code).
from typing import TypedDict


class A(TypedDict):
    x: int


class B(A):
    y: int


def run(b: B) -> int:
    for v in b.values():
        v.indices(3)
    return 0
