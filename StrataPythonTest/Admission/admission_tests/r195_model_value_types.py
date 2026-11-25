# The value of a call of a model function has the builtin type that the model declares for it, so
# lib.f().append(1) is rejected (unmodelled-member): a str has no append, although a list, which a
# value of unknown type may be, has.
import lib


def h(x) -> None:
    x.append(1)


lib.f().append(1)
