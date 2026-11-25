# A TypedDict with a private key, which the class renames.
from typing import TypedDict


class M(TypedDict):
    __x: int
