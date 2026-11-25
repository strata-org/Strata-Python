# In a method, c is the module's model value c, although the class binds c by a def: a method
# doesn't see its class's names. So f is rejected (model-callbacks).
import lib


def f() -> None:
    pass


c = lib.mk()


class C:
    def c(self) -> int:
        return 7

    def m(self) -> None:
        setattr(c, "a", f)
