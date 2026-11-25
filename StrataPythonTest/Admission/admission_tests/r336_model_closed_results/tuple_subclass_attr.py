# An instance of a model class that derives from tuple.
import lib


def done(n: int) -> None:
    print(n)


t = lib.mknt()
t.a = done
