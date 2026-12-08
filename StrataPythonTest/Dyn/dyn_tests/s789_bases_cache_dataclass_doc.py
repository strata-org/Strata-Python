# Inside dataclass(), the test of O1's __doc__ runs a write of C.__bases__ that raises in
# Meta.mro(), so O1, a class of C's old MRO, stays cut. dataclass() then writes O1.__doc__, and
# the model stops with a gap at that write. Here C's own __doc__ hides O1's, so CPython's output
# shows no stale cache entry.
from dataclasses import dataclass
flag = False
class Meta(type):
    def mro(cls):
        if flag:
            try:
                i.__annotations__
            except AttributeError:
                print("miss1")
            raise ValueError("no")
        return type.mro(cls)

class Doc:
    def __bool__(self):
        global flag
        flag = True
        try:
            C.__bases__ = (N,)
        except ValueError:
            print("raised")
        flag = False
        return False

class O1:
    __doc__ = Doc()
class N(metaclass=Meta): pass
class C(O1, metaclass=Meta): pass
i = C()
dataclass(O1, init=False, repr=False, eq=False, match_args=False)
print("after dataclass")
print(O1.__doc__)
print(type(i.__doc__).__name__)
