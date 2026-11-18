# PyLate v0 finds a TypedDict built with a key it doesn't declare: typed-dict-shape.
from typing import TypedDict


class Movie(TypedDict):
    name: str
    year: int


m = Movie(name="a", year=1, extra=2)
