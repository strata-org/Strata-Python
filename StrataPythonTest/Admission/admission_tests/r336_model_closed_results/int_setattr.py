# As in int_attr, with setattr on the call's value itself.
import lib


def done(n: int) -> None:
    print(n)


setattr(lib.count(), "a", done)
