# A tuple result may be an instance of a subclass of tuple that takes attributes.
import lib


def done(n: int) -> None:
    print(n)


t = lib.pair()
t.a = done
