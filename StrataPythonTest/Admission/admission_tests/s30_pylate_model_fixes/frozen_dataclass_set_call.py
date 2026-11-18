# A frozen dataclass with a list field is unhashable, so set([p]) raises and the handler mutates d while iterating it.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: list


d = {"a": 1}
p = P([1])
try:
    s = set([p])
except TypeError:
    for k in d:
        d["z"] = 1
print("no error")
