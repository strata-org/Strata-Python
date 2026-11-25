# A dunder that no class body of a program class's MRO binds is object's, which the rules don't
# model as a value, so its read is rejected (unmodelled-dunder): P.__init__ and p.__repr__() of a
# dataclass, whose generated methods no class body binds, and K().__repr__() of a class whose body
# binds no __repr__. K.__init__, which K's body binds, is admitted.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: int


class K:
    def __init__(self) -> None:
        self.n = 1


p = P(1)
print(P.__init__, p.__repr__(), K().__repr__(), K.__init__)
