# C's own namespace has a key K("zz"), a str subclass instance whose hash is that of "__setattr__".
# After C.__bases__ = (B,), CPython's update_all_slots looks up each slot's name along C's new MRO,
# which starts with C, so C's dict runs K.__eq__. The model stops with a gap when it makes C.
# K.__eq__ prints only on its first run, since how often CPython runs it depends on the hash seed.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        global loud
        if loud: loud = False; print("K.__eq__ runs")
        return str.__eq__(self, other)
class A: pass
class B: pass
C = type("C", (A,), {"__module__": "__main__", K("zz"): 1})
loud = True
C.__bases__ = (B,)
print("done", [k.__name__ for k in C.__mro__])
