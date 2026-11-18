# A store through a key that isn't a literal assumes the key: typed-dict-shape is unchecked.
from typing import TypedDict


class M(TypedDict):
    name: str
    year: int


m = M(name="x", year=1)
k = "extra" if len([1]) < 5 else "name"; m[k] = "q"
print(m)
