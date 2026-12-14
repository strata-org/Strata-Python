# In CPython 3.12, a `type` statement, or a function or class with type parameters, in a class
# body gives the class an implicit `__classdict__` cell, even where the statement never runs.
# So does a read of `__classdict__` in a method, in a `type` statement or in a type parameter's
# bound, and a read of `__class__` there gives the class its `__class__` cell. The metaclass sees the cells in the namespace, as
# `__classdictcell__` and `__classcell__`.
class M(type):
    def __new__(mcls, name, bases, ns):
        print(name, "__classdictcell__" in ns, "__classcell__" in ns)
        return super().__new__(mcls, name, bases, ns)


class A(metaclass=M):
    while True:
        break
        type T = int


class B(metaclass=M):
    try:
        raise ValueError
        def f[U](self):
            return self
    except ValueError:
        pass


class C(metaclass=M):
    for _ in ():
        continue
        class D[V]:
            pass


class E(metaclass=M):
    def g(self):
        return self


class F(metaclass=M):
    def h(self):
        return 1
        type T = __classdict__


class G(metaclass=M):
    def k(self):
        return 2
        type T = __class__


class H(metaclass=M):
    def m(self):
        return 3
        def g[T: __classdict__]():
            pass


print(F().h(), G().k(), H().m())
