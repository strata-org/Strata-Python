# The names that an evaluated annotation reads must be bound once, before the annotation, in the
# module's scope (ANNO-1, until the pass checks its rules R1 to R7): an unbound name, a name
# rebound later, a name bound under an if, and a class's own name in its method's annotation.
x: Undefined = 1
T = int


def f(a: T) -> T:
    return a


T = str

if len("a") == 1:
    U = int


def g(a: U) -> int:
    return 1


class Node:
    def copy(self) -> Node:
        return self
