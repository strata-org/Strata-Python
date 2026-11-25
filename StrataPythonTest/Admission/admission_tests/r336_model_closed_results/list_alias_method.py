# As in int_alias_attr, with a list that the library gives and a mutating method call.
import lib


def done(n: int) -> None:
    print(n)


x = lib.mkl()
y = x
y.append(done)
