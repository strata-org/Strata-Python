# As in int_attr, with an item store.
import lib


def done(n: int) -> None:
    print(n)


x = lib.count()
x[0] = done
