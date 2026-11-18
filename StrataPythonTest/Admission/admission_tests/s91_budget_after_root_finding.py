# PyLate v0 finishes the root function f, whose loop certainly changes the keys of the dict that it
# iterates, then spends its budget in the next root function, touch: the finding of f still
# rejects the module (mutation-during-iteration).
from dataclasses import dataclass


@dataclass(frozen=True)
class Node:
    left: "Node"
    right: "Node"


def f(x: int) -> int:
    d = {"a": 1}
    for k in d:
        d["b"] = 2
    return x


def touch(n: Node) -> int:
    return 0
