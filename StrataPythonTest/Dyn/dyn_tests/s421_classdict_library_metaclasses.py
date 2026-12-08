# Test: NamedTuple copies __classdictcell__ onto the class without passing it to type.__new__, so the
# __classdict__ cell keeps the class body's namespace; TypedDict passes it on
from typing import NamedTuple, TypedDict
class P(NamedTuple):
    x: int
    def g(self):
        return __classdict__
d = P(1).g()
print(type(d) is dict, "g" in d, "__classdictcell__" in d, type(P.__dict__["__classdictcell__"]).__name__)
class T(TypedDict):
    x: int
    def g(self):
        return __classdict__
print("g" in T.g(None), hasattr(T, "__classdictcell__"))
