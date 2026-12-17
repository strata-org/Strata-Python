# During Z.__bases__ = (B,), the mro() of W1's metaclass makes N over U, a subclass of Z that the
# walk hasn't visited yet, with a namespace key K("zz"). The walk then visits U and N. CPython's
# update_all_slots runs K.__eq__ along N's final MRO. The model stops with a gap when it makes N,
# during the write.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        if loud: print("K.__eq__ runs")
        return str.__eq__(self, other)
class A: pass
class B: pass
class Z(A): pass
N = None
class M(type):
    def mro(cls):
        global N, loud
        if cls.__name__ == "W1" and loud and N is None:
            loud = False
            N = type("N", (U,), {"__module__": "__main__", K("zz"): 1})
            loud = True
        return type.mro(cls)
W1 = M("W1", (Z,), {"__module__": "__main__"})
class U(Z): pass
loud = True
Z.__bases__ = (B,)
print("done", [c.__name__ for c in N.__mro__])
