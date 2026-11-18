# The module's statements change the keys of the dict that the loop iterates, so CPython certainly
# raises RuntimeError at the loop's next step. PyLate v0 finishes the module's statements, then
# spends its budget building touch's recursive parameter, as in a29_pylate_budget: the finding of
# the finished statements still rejects the module (mutation-during-iteration).
from dataclasses import dataclass


@dataclass(frozen=True)
class Node:
    left: "Node"
    right: "Node"


def touch(n: Node) -> int:
    return 0


d = {"a": 1}
for k in d:
    d["b"] = 2
