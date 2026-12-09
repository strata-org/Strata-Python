# As s490_bases_sub_made_during, but K2 has a Python-level __new__: a class Z made during
# C.__bases__ = (B,) over C's subclass K2, which the write hasn't visited yet, and a class Y that a
# nested write moves below K2. The write recomputes the MROs of both.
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
class K2(C):
    def __new__(cls, *args):
        return super().__new__(cls)
log.clear()
armed[0] = True
C.__bases__ = (B,)
print("mro() calls:", log)
print("Z after:", [k.__name__ for k in made[0].__mro__])
print("Y after:", [k.__name__ for k in Y.__mro__])
