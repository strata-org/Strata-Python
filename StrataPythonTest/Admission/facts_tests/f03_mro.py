# The run-time MRO of plain classes and of TypedDict classes.
from typing import TypedDict


class B:
    pass


class C(B):
    pass


class Movie(TypedDict):
    name: str


class Sub(Movie):
    year: int


c = C()
m = Movie(name="a")
