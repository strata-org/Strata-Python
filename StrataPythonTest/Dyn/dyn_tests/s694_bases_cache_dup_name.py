# No own mro(), but the new bases name A twice: CPython reads A.__name__ to build its message,
# after K's bases are set, through the metaclass's __name__ property, which reads K.foo. After the
# undo, the write of U.foo doesn't reach K's method cache. The model stops with a gap at the MRO
# error.
armed = False
seen = []
class M(type):
    @property
    def __name__(cls):
        if armed:
            seen.append(K.foo)
        return "A"
class U(metaclass=M):
    foo = 1
class A(metaclass=M):
    pass
class K(U):
    pass
U.zzz = 0
armed = True
try:
    K.__bases__ = (A, A)
except TypeError as e:
    print("TypeError", e)
armed = False
U.foo = 2
print(K.foo, U.foo, len(seen) > 0)
