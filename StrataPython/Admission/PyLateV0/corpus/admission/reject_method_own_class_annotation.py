"""`unbound-annotation`: a method's annotation names its own class.

The class is not bound while its body runs, so CPython raises NameError.
"""
class Node:
    def link(self, other: Node) -> Node:
        return other


n = Node()
