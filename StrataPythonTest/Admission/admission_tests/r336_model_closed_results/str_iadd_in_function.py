# As in str_iadd_attr, inside a function.
import lib


def done() -> None:
    pass


def g() -> None:
    x = ""
    x += lib.name()
    x.a = done


g()
