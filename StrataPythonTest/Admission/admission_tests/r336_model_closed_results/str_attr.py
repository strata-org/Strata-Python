# As in int_attr, with a str result.
import lib


def done(n: int) -> None:
    print(n)


s = lib.name()
s.cb = done
