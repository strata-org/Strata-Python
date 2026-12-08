# The metaclass's own __getattribute__ runs while CPython builds the message of C3's TypeError for
# the new bases (A, B), after it has set them: its read of K.foo gives K CPython's method-cache tag
# through the new bases only. After the undo, U, K's old base, keeps no tag, so the write of U.foo
# doesn't reach K's method cache, and K.foo still gives 1. The model stops with a gap at the
# TypeError, because the metaclass of A and B has its own __getattribute__.
armed = False
seen = []
class M(type):
    def __getattribute__(cls, n):
        if armed and n == "__name__":
            seen.append(type.__getattribute__(K, "foo"))
        return type.__getattribute__(cls, n)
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
