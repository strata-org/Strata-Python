# PyLate v0 spends its budget building a recursive parameter, so every analysis-based rule of
# the module is unchecked.
from dataclasses import dataclass


@dataclass(frozen=True)
class Node:
    left: "Node"
    right: "Node"


def touch(n: Node) -> int:
    return 0
