# As in int_attr, through a copy: y = x gives y the library's value too.
import lib


def done(n: int) -> None:
    print(n)


x = lib.count()
y = x
y.a = done
