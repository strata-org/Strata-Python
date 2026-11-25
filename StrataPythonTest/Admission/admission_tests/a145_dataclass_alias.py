# The fields of a dataclass that an alias of dataclasses.dataclass makes are names that its
# instances have, as with the name itself: in a program that writes attributes by computed names,
# P(1).fx is admitted.
from dataclasses import dataclass as dc


@dc(frozen=True)
class P:
    fx: int


class A:
    pass


name = "z" + "z"
setattr(A(), name, 1)
print(P(1).fx)
