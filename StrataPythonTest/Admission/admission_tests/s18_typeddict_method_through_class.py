# A dict method called through a TypedDict class runs as the method of its first argument, so
# PyLate v0 finds that setdefault adds a key that Movie doesn't declare: typed-dict-shape.
from typing import TypedDict


class Movie(TypedDict):
    name: str


m = Movie(name="a")
r = Movie.setdefault(m, "year", 1)
