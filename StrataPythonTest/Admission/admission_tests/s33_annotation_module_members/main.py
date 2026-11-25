# An annotation reads a.T and pkg.sub.V when its def runs. a and pkg.sub bind them only under an
# if, so CPython 3.12 raises AttributeError there; a.W is bound at a's top level.
import a
import pkg.sub


def f(x: a.T, y: a.W | None, z: pkg.sub.V) -> int:
    return 1
