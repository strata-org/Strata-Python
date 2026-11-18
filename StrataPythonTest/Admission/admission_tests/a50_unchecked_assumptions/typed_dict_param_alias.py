# m and d may be the same dict, which PyLate v0 assumes they aren't: then d.pop removes a
# required key of m, so typed-dict-shape is not checked.
from typing import TypedDict


class Movie(TypedDict):
    name: str
    year: int


def f(m: Movie, d: dict[str, int]) -> None:
    d.pop("year")
