# A result declared Any may be any value that the library made.
import lib


def done(n: int) -> None:
    print(n)


x = lib.anyv()
x.a = done
