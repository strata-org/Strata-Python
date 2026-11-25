# A cycle of module-level assignments that no model enters, node = node.next, has nothing to do
# with the models, also in a module that imports one.
import lib
from typing import Optional


class Node:
    def __init__(self, nxt: Optional["Node"]) -> None:
        self.next = nxt


node = Node(Node(None))
count = lib.f()
while node is not None:
    count = count + 1
    node = node.next
