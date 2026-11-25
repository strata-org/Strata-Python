# CPython renames the __slots__ entry "__x" of Box to _Box__x and the field __y of the dataclass
# P to _P__y, so b.__x and p.__y outside the classes raise AttributeError. With a computed
# setattr in the program, the pass rejects a read of a name that no class has: these two.
from dataclasses import dataclass


class Box:
    __slots__ = ("__x",)

    def __init__(self) -> None:
        self.__x = 1


@dataclass(frozen=True)
class P:
    __y: int


b = Box()
p = P(1)
setattr(b, "_Box" + "__x", 2)
print(b.__x, p.__y)
