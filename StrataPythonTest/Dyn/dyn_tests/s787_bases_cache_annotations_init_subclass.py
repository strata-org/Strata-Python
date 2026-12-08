# As in s782_bases_cache_annotations_read, but O1's never-set __annotations__ is read in O1's
# __init_subclass__, when the subclass S is created. That read writes {} into O1's namespace, which
# C's method cache doesn't see, so i.__annotations__ still misses. The model stops with a gap at
# that read.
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

class O1(metaclass=Meta):
    def __init_subclass__(cls):
        if cls.__name__ == "S":
            O1.__annotations__
class N(metaclass=Meta): pass
class C(O1, metaclass=Meta): pass
i = C()
flag = True
try:
    C.__bases__ = (N,)
except ValueError:
    print("raised")
flag = False
class S(O1): pass
try:
    print(i.__annotations__)
except AttributeError:
    print("miss2")
