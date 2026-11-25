# A TypedDict with a private item, which CPython renames to _M__x: the pass rejects the item.
from typing import TypedDict


class M(TypedDict):
    __x: int
