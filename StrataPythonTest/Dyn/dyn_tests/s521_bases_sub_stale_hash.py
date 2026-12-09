# S defines __eq__, so its __hash__ is None, and CPython's update_all_slots doesn't reach X through
# S for __hash__, so X stays unhashable although its new MRO gives Q.__hash__ first. Dyn stops with
# a gap at the write.
class A: pass
class Q:
    def __hash__(self): return 7
class L(Q): pass
class C(Q): pass
class S(C):
    def __eq__(self, o): return self is o
class X(L, S): pass
def show(label):
    try: h = hash(X())
    except TypeError as e: h = "TypeError: " + str(e)
    print(label, [k.__name__ for k in X.__mro__], "hash(X()) =", h, " X.__hash__ is Q.__hash__:", X.__hash__ is Q.__hash__)
show("before:")
C.__bases__ = (A,)
show("after: ")
class Fresh(L, S): pass
try: print("Fresh:", [k.__name__ for k in Fresh.__mro__], "hash(Fresh()) =", hash(Fresh()))
except TypeError as e: print("Fresh: TypeError", e)
