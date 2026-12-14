# `type` statements and type parameters are rejected.  In a class body, each of them gives the
# class an implicit `__classdict__` cell in CPython, so the whole class is rejected.
type Alias = int


def f[T](x):
    return x


class C:
    type T = int

    def m[U](self):
        return self

    class D[V]:
        pass
