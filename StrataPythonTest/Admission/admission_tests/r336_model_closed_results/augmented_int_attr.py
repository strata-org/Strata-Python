# x = 0 then x += lib.count(): a model call counts in an augmented assignment too, whatever its
# declared result (str_iadd_attr shows why), so the write of done into x is rejected.
import lib


def done(n: int) -> None:
    print(n)


x = 0
x += lib.count()
x.a = done
