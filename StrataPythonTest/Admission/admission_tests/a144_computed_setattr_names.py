# In a program that writes attributes by computed names, a plain read of a name that a program
# object has is admitted: a field of a dataclass, an attribute that the program writes, and a
# method. Only a name that no type and no program class has is rejected there.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    fx: int


class A:
    def m(self) -> int:
        return 2


a = A()
a.w = 3
name = "z" + "z"
setattr(a, name, 4)
print(P(1).fx, a.w, a.m())
