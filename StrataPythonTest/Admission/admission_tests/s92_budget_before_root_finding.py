# As s91_budget_after_root_finding, with the two root functions swapped: PyLate v0 spends its
# budget in touch and doesn't analyse f, so it finds nothing, and every analysis-based rule is
# unchecked.
from dataclasses import dataclass


@dataclass(frozen=True)
class Node:
    left: "Node"
    right: "Node"


def touch(n: Node) -> int:
    return 0


def f(x: int) -> int:
    d = {"a": 1}
    for k in d:
        d["b"] = 2
    return x
