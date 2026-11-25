# As in int_alias_attr, with an instance of a model class.
import lib


def done(n: int) -> None:
    print(n)


x = lib.mkc()
y = x
y.a = done
