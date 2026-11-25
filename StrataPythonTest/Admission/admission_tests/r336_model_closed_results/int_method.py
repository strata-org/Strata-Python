# As in int_attr, with a mutating method call.
import lib


def done(n: int) -> None:
    print(n)


x = lib.count()
x.append(done)
