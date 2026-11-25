# x = 1 then x <<= lib.flt(): a library subclass of float may add __rlshift__, which float lacks.
import lib


def done(n: int) -> None:
    print(n)


x = 1
x <<= lib.flt()
x.a = done
