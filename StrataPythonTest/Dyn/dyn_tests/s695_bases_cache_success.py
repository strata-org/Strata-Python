# K's own mro() looks K up, and the write succeeds. CPython clears K's method-cache tag at the end
# of the write, so later writes of U (still in the new MRO, through W) and of W reach K.
class U:
    foo = 1
class W(U):
    pass
armed = False
class M(type):
    def mro(cls):
        if armed:
            print("in mro", cls.foo)
        return type.mro(cls)
class K(U, metaclass=M):
    pass
U.zzz = 0
armed = True
K.__bases__ = (W,)
armed = False
print(K.foo)
U.foo = 2
print(K.foo, U.foo)
W.foo = 3
print(K.foo)
