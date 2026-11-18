# A frozen dataclass with a list field is unhashable, so {p: 1} raises and the handler mutates d while iterating it.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: list


d = {"a": 1}
p = P([1])
try:
    s = {p: 1}
except TypeError:
    for k in d:
        d["z"] = 1
print("no error")
