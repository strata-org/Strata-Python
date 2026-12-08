# An undone write without an own mro(), under a user metaclass that has none of the hooks that
# CPython's MRO message runs: no Python code runs during the write, so CPython's method cache stays
# right, and a write of U after a read of K.foo reaches K.
class M(type):
    def helper(cls):
        return 0
class U(metaclass=M):
    foo = 1
class A(metaclass=M):
    pass
class B(A):
    pass
class K(U):
    pass
U.zzz = 0
try:
    K.__bases__ = (A, B)
except TypeError as e:
    print("TypeError", e)
print(K.foo)
U.foo = 2
print(K.foo, U.foo)
