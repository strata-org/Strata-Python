# A program can't set CPython's recursion limit, even with a model of sys. The Python semantics
# assumes CPython's default limit of 1000. On a program object, setrecursionlimit is an ordinary
# attribute.
import sys
import sys as s
from sys import setrecursionlimit
from sys import setrecursionlimit as srl

sys.setrecursionlimit(100)
s.setrecursionlimit(100)
getattr(sys, "setrecursionlimit")(100)


class C:
    pass


C().setrecursionlimit()
