# An evaluated annotation must evaluate in CPython 3.12 (ANNO-1). Each of these raises
# TypeError: a string operand of |, a subscript of a class that isn't generic, and generics with
# the wrong number of arguments; also Optional[int,], a special form as an argument or as an
# operand of |, a value as an operand of |, and a builtin's generic alias | a string.
from typing import Callable, Dict, List, Literal, Optional


class K:
    x: int


def union_with_string(x: int | "str") -> int:
    return 1


def class_subscript(x: K[int]) -> int:
    return 1


def optional_of_two(x: Optional[int, str]) -> int:
    return 1


def list_of_two(x: List[int, str]) -> int:
    return 1


def dict_of_one(x: Dict[str]) -> int:
    return 1


def literal_values(x: Literal["a", 1, None]) -> int | None:
    return 1


X = 5


def optional_tuple(x: Optional[int,]) -> int:
    return 1


def bare_special_argument(x: List[Optional]) -> int:
    return 1


def bare_special_operand(x: Optional | int) -> int:
    return 1


def value_operand(x: X | int) -> int:
    return 1


def builtin_alias_or_string(x: list[int] | "K") -> int:
    return 1


# Valid in CPython 3.12, but not modelled yet: rejected as unmodelled.
def callable_form(x: Callable[[int], str]) -> int:
    return 1


def string_forward_reference(x: "List[int]") -> int:
    return 1
