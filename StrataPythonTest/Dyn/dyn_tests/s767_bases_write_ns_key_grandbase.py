# The key K("zz"), a str subclass instance with the hash of "__setattr__", is in Y, a base of the new
# base X. After C.__bases__ = (X,), CPython's update_all_slots looks up each slot's name along C's
# whole new MRO, so Y's dict runs K.__eq__. The model stops with a gap when it makes Y.
# K.__eq__ prints only on its first run, since how often CPython runs it depends on the hash seed.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        global loud
        if loud: loud = False; print("K.__eq__ runs")
        return str.__eq__(self, other)
Y = type("Y", (), {"__module__": "__main__", K("zz"): 1})
class X(Y): pass
class A: pass
class C(A): pass
loud = True
C.__bases__ = (X,)
print("done", [k.__name__ for k in C.__mro__])
