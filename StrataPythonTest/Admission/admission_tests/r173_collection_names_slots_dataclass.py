# A subclass of a builtin collection may not define a name that the collection has, also through a
# __slots__ entry, which hides list.append, also when __slots__ is a single string or is annotated,
# or through a name that @dataclass generates, such as __init__ or __eq__ (mro-bypass).
from dataclasses import dataclass


class Z(list):
    __slots__ = ("append",)


class Y(list):
    __slots__ = "append"


class Q(list):
    __slots__: tuple = ("append",)


@dataclass(frozen=True)
class L(list):
    x: int
