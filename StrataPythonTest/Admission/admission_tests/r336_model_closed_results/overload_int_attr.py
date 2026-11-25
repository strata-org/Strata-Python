# The call picks the overload of pick that declares an int result: as in int_attr.
import lib


def done(n: int) -> None:
    print(n)


x = lib.pick(1)
x.a = done
