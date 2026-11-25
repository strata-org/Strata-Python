# A stub's return type is closed (CGEN-10): everything that the returned value can hold has a
# type that the pass follows. Annotated aliases, aliases of other program modules, the bases and
# fields of classes, and a field that a method writes without an annotation are followed.
from typing import Any, List, Optional, TypeAlias
from types_m import JSON, L
import types_m

A: TypeAlias = Any
B: TypeAlias = list
C: Any = Any


class R:
    x: Any


class U:
    def __init__(self) -> None:
        self.x = 1


class MyList(list):
    pass


class Holder:
    items: List[R]


def alias_any() -> A: ...


def alias_list() -> B: ...


def annotated_any() -> C: ...


def imported_any() -> JSON: ...


def imported_list() -> L: ...


def module_any() -> types_m.JSON: ...


def field_any() -> R: ...


def unannotated_field() -> U: ...


def list_subclass() -> MyList: ...


def nested_field() -> Optional[Holder]: ...
