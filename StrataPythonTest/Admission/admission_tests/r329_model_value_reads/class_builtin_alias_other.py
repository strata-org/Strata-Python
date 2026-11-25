# As class_builtin_alias.py, with the class's method named other.
import lib

L = len


class K:
    def m(self, d=L(lib.C())) -> None:
        pass

    def other(self) -> int:
        return 7
