# Test: library metaclasses and the __class__ cell: NamedTuple doesn't pass __classcell__ on to
# type.__new__, so __build_class__ raises; TypedDict passes it on
from typing import NamedTuple, TypedDict
try:
    class P(NamedTuple):
        x: int
        def f(self):
            return super().__repr__()
except RuntimeError as e:
    print(e)
class T(TypedDict):
    x: int
    def f(self):
        return __class__
print(T.f(None) is T, hasattr(T, "__classcell__"))
