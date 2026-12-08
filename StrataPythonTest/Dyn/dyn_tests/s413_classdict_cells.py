# Test: a function in a class body reads __classdict__, the class's own dict once type.__new__ has
# run; a metaclass that drops __classdictcell__, and a body that declares it global, leave the
# body's namespace in the cell; a class nested in a method reads the method's class's dict; and a
# metaclass that gives type() the body's __class__ cell as __classdictcell__ puts that class's dict
# in it; a comprehension that binds __classdict__ itself, or is in one that does, reads that variable,
# also in a class that declares __classdict__ global
class A:
    x = 1
    def f(self):
        return __classdict__
h = A().f()
print(type(h) is dict, isinstance(h, dict), h is h, h is not A.__dict__)
print(h["x"], "x" in h, "f" in h, "__classdictcell__" in h, "y" in h)
try:
    h["y"]
except KeyError as e:
    print("KeyError", e)
del h
class Drop(type):
    def __new__(mcls, name, bases, ns):
        ns = dict(ns)
        del ns["__classdictcell__"]
        return super().__new__(mcls, name, bases, ns)
class B(metaclass=Drop):
    x = 2
    def f(self):
        return __classdict__
d = B().f()
print(type(d) is dict, d["x"], "__classdictcell__" in d, hasattr(B, "__classdictcell__"))
d["z"] = 3
print(d["z"], hasattr(B, "z"))
class G:
    global __classdictcell__
    x = 4
    def f(self):
        return __classdict__
print(G().f()["x"], "__classdictcell__" in G().f(), hasattr(G, "__classdictcell__"))
def run():
    class B:
        def outer(self):
            class D:
                c = __classdict__
                def m(self):
                    return __classdict__
            return D
    D = B().outer()
    return "outer" in D.c, "m" in D().m(), "outer" in D().m()
print(run())
class Q:
    x = 5
    fs = [f for f in [lambda: __classdict__["x"]]]
    gs = [f for f in [lambda: "x" in __classdict__, lambda: "nope" in __classdict__]]
print(Q.fs[0](), [g() for g in Q.gs])
class S:
    __slots__ = ("__classdictcell__",)
    def f(self):
        return __classdict__
print("f" in S.f(None))
class M(type):
    def __new__(m, name, bases, ns):
        X = type("X", (), {"__classdictcell__": ns["__classcell__"], "__module__": "m"})
        print(type(ns["f"](None)).__name__, hasattr(X, "__classdictcell__"))
        return super().__new__(m, name, bases, ns)
class K(metaclass=M):
    def f(self):
        return __class__
print(K().f() is K)
class E:
    xs = [__classdict__ for __classdict__ in (1, 2)]
    ys = [[__classdict__ for _ in (1,)] for __classdict__ in (1, 2)]
    zs = [[(lambda: __classdict__) for _ in (1,)] for __classdict__ in (1, 2)]
    fs = [(lambda: __classdict__) for __classdict__ in (1, 2)]
    def m(self):
        return __classdict__
print(E.xs, E.ys, [f() for l in E.zs for f in l], [f() for f in E.fs], "m" in E().m())
__classdict__ = 1
class GB:
    global __classdict__
    fs = [(lambda: __classdict__) for __classdict__ in (1, 2)]
print([f() for f in GB.fs], __classdict__)
del __classdict__
