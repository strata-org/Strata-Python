# An __annotations__ object whose class defines a __class__ property: CPython reads it in
# get_annotations's isinstance checks, before and after the namespace copy.
import dataclasses
class A:
    @property
    def __class__(self):
        print("class read")
        return int
class S(str):
    def __hash__(self):
        print("hash")
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": A(), S("k"): 1})
print("made")
try:
    dataclasses.dataclass(C)
except ValueError as e:
    print("ValueError")
