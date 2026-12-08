# No own mro(), but C3 finds no order for the new bases: CPython hashes the head classes A and B
# through their metaclass's __hash__ to build its message, after K's bases are set. That __hash__
# reads K.foo, which tags K through its new bases only, so after the undo the write of U.foo
# doesn't reach K's method cache. The model stops with a gap at the MRO error.
armed = False
seen = []
class M(type):
    def __hash__(cls):
        if armed:
            seen.append(K.foo)
        return id(cls) >> 4
class U(metaclass=M):
    foo = 1
class A(metaclass=M):
    pass
class B(A):
    pass
class K(U):
    pass
U.zzz = 0
armed = True
try:
    K.__bases__ = (A, B)
except TypeError as e:
    print("TypeError", e)
armed = False
U.foo = 2
print(K.foo, U.foo, len(seen) > 0)
