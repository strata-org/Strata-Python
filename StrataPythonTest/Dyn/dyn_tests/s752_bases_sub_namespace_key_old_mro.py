# A key of A's namespace has the hash of "__setattr__" and a user __eq__. A is Z's old base, so it
# is on the old MROs of Z and of its subclass W, but not on their new ones. After the write to
# Z's __bases__, CPython's update_all_slots looks up the type slots' names along the new MROs
# only, so K.__eq__ doesn't run. The model stops with a gap when it makes A.
loud = False
class K(str):
    def __hash__(self):
        return hash("__setattr__")
    def __eq__(self, other):
        if loud:
            print("K.__eq__ runs")
        return str.__eq__(self, other)
A = type("A", (), {"__module__": "__main__", K("zz"): 1})
class B:
    pass
class Z(A):
    pass
class W(Z):
    pass
loud = True
Z.__bases__ = (B,)
print("done", [c.__name__ for c in W.__mro__])
