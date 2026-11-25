# Bases that stand for one of two classes, chosen at run time: a conditional expression, and a
# name that each branch of an if statement binds. A class whose two candidates are exceptions is an
# except type.
class A:
    def m(self) -> int:
        return 1


class B:
    def m(self) -> int:
        return 2


flag = len("ab") == 2
if flag:
    X = A
else:
    X = B


class C(X):
    pass


class D(A if flag else B):
    pass


class E(C):
    pass


class Err(ValueError if flag else KeyError):
    pass


def f() -> int:
    try:
        raise Err()
    except Err:
        return 1


print(C().m(), D().m(), E().m(), f())
