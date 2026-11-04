# A class body whose names depend on run-time values, or that binds a name twice.
from dataclasses import dataclass


class Conn:
    if fast:
        def __init__(self):
            self.buf = b""
    else:
        def __init__(self):
            self.lines = []


class Many:
    for i in range(3):
        pass

    while False:
        pass

    match x:
        case 1:
            pass


@dataclass
class P:
    x: int = 1
    x = "s"


class U:
    x = 0
    del x


class V:
    def m(self):
        pass

    def m(self, a):
        pass

    n = 1
    n += 1
    __p = 1
    _V__p = 2


class W:
    def h(self, a=(y := 2)):
        pass

    y = 3


class X:
    size = 1

    @size.setter
    def size(self, v):
        pass


class Y:
    flag and (y := 1)


def overload(f):
    return f


class Z:
    @overload
    def f(self):
        pass

    def f(self, a):
        pass
