# v may pick the overload of pick that declares a list result, which may be the library's list.
import lib


def done(n: int) -> None:
    print(n)


def g(v: object) -> None:
    x = lib.pick(v)
    x.append(done)
