# x = K() then x += lib.count(): K's __add__ returns its operand, so x is the library's int.
import lib


def done() -> None:
    pass


class K:
    def __add__(self, o):
        return o


def g() -> None:
    x = K()
    x += lib.count()
    x.a = done


g()
