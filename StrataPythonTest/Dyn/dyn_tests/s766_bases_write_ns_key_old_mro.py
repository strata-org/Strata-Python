# The old base X has a namespace key K("zz"), a str subclass instance whose hash is that of
# "__setattr__". After C.__bases__ = (B,), CPython looks up each slot's name along C's new MRO only,
# which no longer holds X, so no K.__eq__ runs. The model stops with a gap when it makes X.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        if loud: print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
class B: pass
class C(X): pass
loud = True
C.__bases__ = (B,)
print("done", [k.__name__ for k in C.__mro__])
