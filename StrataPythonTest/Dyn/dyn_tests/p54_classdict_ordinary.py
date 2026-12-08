# Reads of __classdict__ that CPython resolves as ordinary names: no class here gets the implicit cell.
try:
    class A:
        x = __classdict__
except NameError as e:
    print("A", e)


def top():
    return __classdict__


try:
    top()
except NameError as e:
    print("top", e)

__classdict__ = "g"


class B:
    x = __classdict__

    def f(self, d=__classdict__) -> __classdict__:
        return d

    lam = lambda d=__classdict__: d


print("B", B.x, B().f(), B.lam(), B.f.__annotations__["return"])


class C:
    def f(self):
        global __classdict__

        def g():
            return __classdict__

        return __classdict__, g()

    def h(self):
        __classdict__ = 2

        def g():
            return __classdict__

        return __classdict__, g()


print("C", C().f(), C().h())


def outer():
    __classdict__ = "f"

    class D:
        x = __classdict__

    return D.x


print("outer", outer())


class E:
    fs = [(lambda: __classdict__) for __classdict__ in (1, 2)]


print("E", [f() for f in E.fs])
