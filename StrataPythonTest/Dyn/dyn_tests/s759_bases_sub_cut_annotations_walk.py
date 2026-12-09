# B's metaclass has its own mro(), so CPython's recomputation of B, in the write to A.__bases__,
# clears B's method-cache tag but not D's. The read of d.__annotations__ in B's mro() put a miss
# into D's method cache. Inside D's mro(), while the write runs, the read of B.__annotations__
# puts a new dict into B's namespace, which doesn't reach D's cache, so d.__annotations__ still
# raises. The model stops with a gap at the read of B.__annotations__.
flag = False

class MB(type):
    def mro(cls):
        if flag:
            try:
                d.__annotations__
            except AttributeError:
                print("miss1")
        return type.mro(cls)

class MD(MB):
    def mro(cls):
        if flag:
            B.__annotations__
            try:
                print(d.__annotations__)
            except AttributeError:
                print("miss2")
        return type.mro(cls)

class R: pass
class A(R): pass
class N: pass
class B(A, metaclass=MB): pass
class D(B, metaclass=MD): pass
d = D()
flag = True
A.__bases__ = (N,)
flag = False
print(D.__mro__)
