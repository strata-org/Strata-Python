# x = "" then x += lib.name(): a library subclass of str may add __radd__, which str lacks, and
# return itself, so x may be the library's value.
import lib


def done(n: int) -> None:
    print(n)


x = ""
x += lib.name()
x.a = done
