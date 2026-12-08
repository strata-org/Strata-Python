# An mro() result with a C type that a library piece makes fails CPython's layout check: each of
# these C types has a layout of its own.
from typing import NamedTuple


class P(NamedTuple):
    a: int


for x in (type(list[int]), type(int | str), type(P.__dict__["a"])):
    class M(type):
        def mro(cls, x=x):
            return [cls, x, object]
    try:
        class C(metaclass=M):
            pass
        print(x.__name__, "accepted")
    except TypeError as e:
        print(x.__name__, e)


# The layout check fails at the C type, before the item after it, which isn't a class.
class N(type):
    def mro(cls):
        return [type(int | str), 0]


try:
    class D(metaclass=N):
        pass
except TypeError as e:
    print(e)
