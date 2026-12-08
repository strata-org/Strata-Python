# Inside C's own mro(), during a write of C.__bases__ that then succeeds: i.__annotations__ misses,
# O1's never-set __annotations__ is read, which writes {} into O1's namespace, and i.__annotations__
# is read again. C got CPython's method-cache tag through its new base, so the write to O1's
# namespace doesn't reach C's method cache, and the second read still misses. The model stops with
# a gap at the read of O1's __annotations__.
flag = False

class Meta(type):
    def mro(cls):
        if flag:
            try:
                i.__annotations__
                print("hit1")
            except AttributeError:
                print("miss1")
            O1.__annotations__
            try:
                print(i.__annotations__)
            except AttributeError:
                print("miss2")
        return type.mro(cls)

class O1(metaclass=Meta): pass
class N(metaclass=Meta): pass
class C(O1, metaclass=Meta): pass
i = C()
flag = True
C.__bases__ = (N,)
flag = False
try:
    print(i.__annotations__)
except AttributeError:
    print("miss3")
