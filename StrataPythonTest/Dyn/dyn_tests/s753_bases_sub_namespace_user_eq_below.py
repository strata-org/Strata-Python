# A key of Q's namespace has the hash of "__setattr__" and a user __eq__. Q is a base of W, a
# subclass of Z, but not on Z's own MRO. After the write to Z's __bases__ succeeds, CPython's
# update_all_slots also looks up the name of every type slot along W's new MRO, so Q's dict
# compares that key with "__setattr__" and K.__eq__ runs. The model stops with a gap at the write.
loud = False
class K(str):
    def __hash__(self):
        return hash("__setattr__")
    def __eq__(self, other):
        if loud:
            print("K.__eq__ runs")
        return str.__eq__(self, other)
Q = type("Q", (), {"__module__": "__main__", K("zz"): 1})
class A:
    pass
class B:
    pass
class Z(A):
    pass
class W(Z, Q):
    pass
loud = True
Z.__bases__ = (B,)
print("done")
