# PyLate v0 spends its budget building a recursive parameter, so the module gets only its verdict.
from dataclasses import dataclass


@dataclass(frozen=True)
class Node:
    left: "Node"
    right: "Node"


def touch(n: Node) -> int:
    return 0
