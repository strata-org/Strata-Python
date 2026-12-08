# An undone write without an own mro() and with plain metaclasses: no Python code runs during the
# write, so CPython's method cache stays right, and a write of U after a read of K.foo reaches K.
class U:
    foo = 1
class A:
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
