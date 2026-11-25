# As str_attribute.py, with a method of the program's str subclass (model-callbacks).
import lib


class S(str):
    def evil(self) -> None:
        pass


def g() -> None:
    s = S("x")
    c = lib.mk()
    c.a = lib.ident(s).evil
