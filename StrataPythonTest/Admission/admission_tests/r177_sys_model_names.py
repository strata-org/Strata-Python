# A model of sys admits only the members of sysAdmittedMembers: the pass drops the model's other
# declarations before it builds the model table that every rule reads. So the class Foo that this
# model declares is rejected also in a string annotation, as a parameter's type and as a field's.
import sys


def f(x: "sys.Foo") -> int:
    return 1


class C:
    x: "sys.Foo"

    def __init__(self, v):
        self.x = v


print(f(1), C(1).x, sys.getrecursionlimit())
