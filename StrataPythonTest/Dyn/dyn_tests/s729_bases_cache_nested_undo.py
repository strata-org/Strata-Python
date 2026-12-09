# During the write K1.__bases__ = (V,), the mro() of T, below S, looks T2 up and writes C2.__bases__
# = (Z,). C2 is S's other base, and its metaclass has its own mro(), so CPython clears C2's tag
# only. The inner write recomputes S1 and raises below it, before it reaches S, which only the outer
# write recomputed, so CPython's later write to C2 misses T2's entry. The model keeps C2's old MRO
# counted and stops with a gap at that write. The program reads T2.foo right before and right after
# that write, on one line, so that no other lookup can replace that entry in CPython's method cache,
# and CPython gives the old value both times. The last read of T2.foo comes after the outer
# __bases__ write has succeeded, which in CPython clears the tags of K1 and of all its subclasses,
# so it gives 2.
class U: pass
class V: pass
class Y: pass
class Z: pass
stage = 0
class M(type):
    def mro(cls):
        global stage
        if stage == 1 and cls.__name__ == "T":
            print("T2.foo", T2.foo)
            stage = 2
            try:
                C2.__bases__ = (Z,)
            except ValueError as e:
                print("W2 ValueError", e)
            stage = 3
            a = T2.foo; C2.foo = 2; b = T2.foo
            print("in T's mro()", a, b)
        if stage == 2 and cls.__name__ == "S1c":
            raise ValueError("stop W2")
        return type.mro(cls)
class MS(M):
    mro = type.mro
class MT(MS):
    mro = M.mro
class K1(U): pass
class C1(K1): pass
class C2(Y, metaclass=M):
    foo = 1
class S1(C2, metaclass=MS): pass
class S1c(S1, metaclass=MT): pass
class S(C1, C2, metaclass=MS): pass
class T(S, metaclass=MT): pass
class T2(S): pass
print(T2.foo)
stage = 1
K1.__bases__ = (V,)
stage = 0
print(T2.foo, [k.__name__ for k in T2.__mro__])
