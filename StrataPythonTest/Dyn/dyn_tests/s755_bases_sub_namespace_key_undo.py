# The key in Z's new base B, and the mro() of W's metaclass raises during the write. CPython undoes
# the write and doesn't run update_all_slots, so no K.__eq__ runs. The model gaps when it makes B.
loud = False
n = 0
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        global n
        if loud: n += 1
        return str.__eq__(self, other)
class M(type):
    def mro(cls):
        if loud: raise ValueError("no")
        return type.mro(cls)
B = type("B", (), {"__module__": "__main__", K("zz"): 1})
class A: pass
class Z(A): pass
W = M("W", (Z,), {"__module__": "__main__"})
loud = True
try:
    Z.__bases__ = (B,)
except ValueError as e:
    print("ValueError", e)
loud = False
print("eq calls", n, [c.__name__ for c in Z.__mro__])
