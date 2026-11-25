# A with statement binds what CM.__enter__ gives, f, to c.a (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


class CM:
    def __enter__(self) -> object:
        return f

    def __exit__(self, *a: object) -> None:
        pass


def g() -> None:
    c = lib.mk()
    with CM() as c.a:
        pass
