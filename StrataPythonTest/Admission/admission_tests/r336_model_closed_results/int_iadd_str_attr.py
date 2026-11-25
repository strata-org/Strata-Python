# x = 0 then x += lib.name(): int + str falls to the str subclass's __radd__, as in str_iadd_attr.
import lib


def done(n: int) -> None:
    print(n)


x = 0
x += lib.name()
x.a = done
