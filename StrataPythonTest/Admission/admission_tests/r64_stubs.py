# A function without a body (a stub) needs a return annotation that doesn't mention Any
# (CGEN-10), also through an alias. It names no generic without type arguments (by design: list,
# a bare List alias, a user generic), and not object or a string "Any". Any other string is a
# forward reference (not yet).
import typing
from typing import Any, Generic, List, TypeVar

T = TypeVar("T")

AnyList = List[Any]


def no_return(x: int): ...


def returns_any(x: int) -> Any: ...


def param_any(x: Any) -> int: ...


def alias_any(x: int) -> AnyList:
    ...
    if False:
        pass


def bare_list() -> list: ...


Bare = List


def alias_bare() -> Bare: ...


class Node(Generic[T]):
    pass


def bare_user_generic() -> Node: ...


def returns_object() -> object: ...


def string_any() -> "Any": ...


def string_forward() -> "Node[int]": ...


def attribute_any() -> typing.Any: ...


# An `if False:` block with an `else` is no stub's: CPython runs the `else` block at each call,
# so the `...` before it is a constant that no rule admits there (VALS-1).
def stub_with_else(x: int) -> int:
    ...
    if False:
        pass
    else:
        return x
