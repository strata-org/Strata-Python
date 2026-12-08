# K's own mro() reads K.foo along K's old MRO while K's bases are already (V,), and refuses the new
# bases. After the undo, CPython's write of U.foo doesn't reach K's method cache: it prints "1 2".
# The model stops with a gap at that write.
class U:
    foo = 1
class V:
    pass
class M(type):
    def mro(cls):
        if getattr(cls, "foo", None) == 1 and V in cls.__bases__:
            raise TypeError("refused")
        return type.mro(cls)
class K(U, metaclass=M):
    pass
try:
    K.__bases__ = (V,)
except TypeError as e:
    print("TypeError", e)
U.foo = 2
print(K.foo, U.foo)
