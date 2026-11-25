# Stubs whose return types are closed: a recursive class through a string field annotation, a
# subclass of a parameterized generic, an inherited annotated field, an alias and a class of
# another program module, and Literal's string values.
from typing import Dict, List, Literal, Optional, Tuple
from shapes import Point, Points


class Node:
    value: int
    next: Optional["Node"]


class Table(Dict[str, int]):
    pass


class Base:
    x: int


class Derived(Base):
    def set(self) -> None:
        self.x = 2


def head() -> Node: ...


def table() -> Table: ...


def derived() -> Tuple[Derived, int]: ...


def points() -> Points: ...


def point() -> Optional[Point]: ...


def mode() -> List[Literal["r", "w"]]: ...


class Shape:
    sides: int

    def __init__(self) -> None:
        self.sides = 0


class Square(Shape):
    width: int

    def __init__(self) -> None:
        super().__init__()
        self.width = 1


def shape() -> Shape: ...
