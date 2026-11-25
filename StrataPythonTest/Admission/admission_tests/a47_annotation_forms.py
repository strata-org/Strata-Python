# Annotations that CPython 3.12 evaluates: a typing alias | a string, a string | a typing alias,
# and a class whose base is a builtin's generic alias.
from typing import List, Optional


class K(list[int]):
    pass


def joined(x: List[int] | "K") -> int:
    return 1


def joined_back(x: "K" | List[int]) -> int:
    return 1


def optional_or_string(x: Optional[int] | "K") -> int:
    return 1


print(joined(K()), joined_back(K()), optional_or_string(None))
