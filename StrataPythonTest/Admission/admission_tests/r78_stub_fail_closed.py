# The stub rule (CGEN-10) fails closed: a return type that it doesn't follow to its end is open,
# one stub for each case.
import dataclasses
import typing
from dataclasses import dataclass
from typing import Any, List, Literal, NoReturn, TypeAlias

Cyc1 = Cyc2
Cyc2 = Cyc1
V = int
V = str
Alias = List[int]


def mk():
    return int


class K:
    x: int


if len("a") == 1:
    class Late:
        x: int


class Static:
    x: int

    @staticmethod
    def put(o) -> None:
        o.x = 1

    @classmethod
    def make(cls) -> None:
        cls.x = 1


class Renamed:
    x: int

    def __init__(self) -> None:
        s = self
        s.x = 1


class Nested:
    x: int

    def __init__(self) -> None:
        def go(o):
            o.x = 1

        go(self)


def cycle() -> Cyc1: ...


def unbound() -> Missing: ...


def function_name() -> mk: ...


def twice() -> V: ...


def imported_library() -> dataclass: ...


def library_attribute() -> dataclasses.dataclass: ...


def class_attribute() -> K.x: ...


def typing_unclassified() -> typing.Generic: ...


def builtin_function() -> len: ...


def nested_class() -> Late: ...


def module() -> dataclasses: ...


def property_value() -> property: ...


def exception() -> ValueError: ...


def bare_type_alias() -> TypeAlias: ...


def typing_subscript() -> NoReturn[int]: ...


def builtin_subscript() -> int[str]: ...


def class_subscript() -> K[int]: ...


def nested_class_subscript() -> Late[int]: ...


def alias_subscript() -> Alias[int]: ...


def form() -> [int]: ...


def literal_any() -> Literal[Any]: ...


def list_ellipsis() -> List[...]: ...


def parameter(x: Missing) -> int: ...


def static_stores() -> Static: ...


def renamed_self() -> Renamed: ...


def nested_function() -> Nested: ...


class Base:
    x: int

    def __init__(self) -> None:
        self.x = 1


class Sub(Base):
    def __init__(self) -> None:
        super().__init__()
        self.extra = 2


def base() -> Base: ...


def class_object() -> type[K]: ...
