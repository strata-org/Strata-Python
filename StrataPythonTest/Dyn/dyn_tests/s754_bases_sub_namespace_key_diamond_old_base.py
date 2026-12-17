# The key in Z's old base A, and a diamond D(B1, B2) below Z. D's first visit, through B1, gives an
# MRO that still holds A, and its second gives D's final MRO, without A. CPython's update_all_slots
# looks up the type slots' names along the final MROs only, so K.__eq__ doesn't run. The model
# stops with a gap when it makes A.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        if loud: print("K.__eq__ runs")
        return str.__eq__(self, other)
A = type("A", (), {"__module__": "__main__", K("zz"): 1})
class B: pass
class Z(A): pass
class B1(Z): pass
class B2(Z): pass
class D(B1, B2): pass
loud = True
Z.__bases__ = (B,)
print("done", [c.__name__ for c in D.__mro__])
