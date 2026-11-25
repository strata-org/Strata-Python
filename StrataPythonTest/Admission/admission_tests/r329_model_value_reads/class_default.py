# The default writes f into the model value c: the class's def c comes later, so the default reads
# the module's c (LOAD_NAME), and f is rejected (model-callbacks).
import lib


def f() -> None:
    pass


c = lib.mk()


class C:
    def m(self, d=setattr(c, "a", f)) -> None:
        pass

    def c(self) -> int:
        return 7
