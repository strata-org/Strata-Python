# An annotation-only dunder name in a class body is a dataclass field, which the constructor
# writes: __class__ changes the object's class, and __dict__ replaces its namespace.
from dataclasses import dataclass


@dataclass
class K:
    __class__: object


@dataclass
class D:
    __dict__: dict


@dataclass
class N:
    __name__: str


class Plain:
    __doc__: str
