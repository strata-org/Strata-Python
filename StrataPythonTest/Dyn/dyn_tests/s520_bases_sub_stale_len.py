# CPython's update_all_slots doesn't reach X through L, which defines __len__ itself, so len(x)
# keeps its old value although X's new MRO gives S.__len__ first. Dyn stops with a gap at the write.
class A: pass
class Q:
    __len__ = list.__len__
class L(Q, list): pass
class C(A): pass
class S(C):
    def __len__(self): return 99
class X(L, S): pass
x = X()
print("before:", [k.__name__ for k in X.__mro__], "len(x) =", len(x), " X.__len__(x) =", X.__len__(x))
C.__bases__ = (Q,)
print("after: ", [k.__name__ for k in X.__mro__], "len(x) =", len(x), " X.__len__(x) =", X.__len__(x))
