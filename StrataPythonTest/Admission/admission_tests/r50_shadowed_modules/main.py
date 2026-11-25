from dataclasses import dataclass
from typing import TypedDict


@dataclass(frozen=True)
class P:
    x: int


class Movie(TypedDict):
    name: str


p = P(1)
