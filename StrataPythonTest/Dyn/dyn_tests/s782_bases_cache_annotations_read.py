# C's own mro() reads i.__annotations__ while C's bases are already the new ones (a miss), then
# raises. CPython tags C through the new base only, so O1, C's old base, keeps no tag after the
# undo: the read of O1's never-set __annotations__, which writes {} into O1's namespace, doesn't
# reach C's method cache, and i.__annotations__ still misses. The model stops with a gap at that
# read.
flag = False

class Meta(type):
    def mro(cls):
        if flag:
            try:
                i.__annotations__
            except AttributeError:
                print("miss1")
            raise ValueError("no")
        return type.mro(cls)

class O1(metaclass=Meta): pass
class N(metaclass=Meta): pass
class C(O1, metaclass=Meta): pass
i = C()
flag = True
try:
    C.__bases__ = (N,)
except ValueError:
    print("raised")
flag = False
O1.__annotations__
try:
    print(i.__annotations__)
except AttributeError:
    print("miss2")
