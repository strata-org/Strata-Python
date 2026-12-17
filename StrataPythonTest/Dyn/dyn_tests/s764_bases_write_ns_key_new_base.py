# The new base X has a namespace key K("zz"), a str subclass instance whose hash is that of
# "__setattr__". After C.__bases__ = (X,), CPython's update_all_slots looks up each slot's name along
# C's new MRO, so X's dict compares K("zz") with "__setattr__" and runs K.__eq__. The model stops
# with a gap when it makes X.
# K.__eq__ prints only on its first run, since how often CPython runs it depends on the hash seed.
loud = False
class K(str):
    def __hash__(self):
        return hash("__setattr__")
    def __eq__(self, other):
        global loud
        if loud:
            loud = False
            print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
class A: pass
class C(A): pass
loud = True
C.__bases__ = (X,)
print("done")
