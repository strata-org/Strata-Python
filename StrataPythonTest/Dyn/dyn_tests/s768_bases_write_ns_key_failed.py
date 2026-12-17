# Two writes that fail, where X's namespace holds the key K("zz"), a str subclass instance with the
# hash of "__setattr__": a duplicate base, and a metaclass's mro() that raises. CPython looks up no
# slot's name after a failed write, so K.__eq__ never runs. The model gaps when it makes X.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        if loud: print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
class A: pass
class C(A): pass
class M(type):
    def mro(cls):
        if loud and cls.__name__ == "D":
            raise ValueError("no")
        return type.mro(cls)
class D(A, metaclass=M): pass
loud = True
try:
    C.__bases__ = (X, X)
except TypeError as e:
    print("TypeError:", e)
try:
    D.__bases__ = (X,)
except ValueError as e:
    print("ValueError:", e)
print("done", [k.__name__ for k in C.__mro__], [k.__name__ for k in D.__mro__])
