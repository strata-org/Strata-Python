# A result declared object may be any value that the library made.
import lib


def done(n: int) -> None:
    print(n)


x = lib.objv()
x.a = done
