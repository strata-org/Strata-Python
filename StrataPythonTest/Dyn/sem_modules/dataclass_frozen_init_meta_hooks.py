# A frozen dataclass's __init__ applied to a class whose metaclass holds object's own __setattr__
# and __delattr__: CPython writes the field into the class's dict, and the model stops with a gap.
from dataclasses import dataclass


@dataclass(frozen=True)
class C:
    a: int


class N(type):
    __setattr__ = object.__setattr__
    __delattr__ = object.__delattr__


class K(metaclass=N):
    pass


C.__init__(K, 5)
print("written", K.__dict__["a"])
