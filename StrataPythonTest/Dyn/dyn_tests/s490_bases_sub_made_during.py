# A class Z made during C.__bases__ = (B,) over C's subclass K2, which the write hasn't visited yet,
# then a nested write that moves Y below K2. Dyn stops with a gap at the nested write: Y's new
# base K2 is over C, which the running write holds.
log = []
class A: pass
class B: pass
class C(A): pass
class P: pass
class Y(P): pass
made = []
armed = [False]
class M(type):
    def mro(cls):
        log.append(cls.__name__)
        if cls.__name__ == "K1" and armed[0] and not made:
            class Z(K2): pass
            made.append(Z)
            print("Z at creation:", [k.__name__ for k in Z.__mro__])
            Y.__bases__ = (K2,)
            print("Y after nested write:", [k.__name__ for k in Y.__mro__])
        return type.mro(cls)
class K1(C, metaclass=M): pass
class K2(C): pass
log.clear()
armed[0] = True
C.__bases__ = (B,)
print("mro() calls:", log)
print("Z after:", [k.__name__ for k in made[0].__mro__])
print("Y after:", [k.__name__ for k in Y.__mro__])
