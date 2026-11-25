# count's declared result is int, but the library may give an instance of a subclass of int
# that takes attributes, so the write of done into x is rejected.
import lib


def done(n: int) -> None:
    print(n)


x = lib.count()
x.a = done
