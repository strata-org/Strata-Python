# == and != of bound methods: CPython compares their functions with == (which may run a user
# __eq__) and their selves with is.
class H:
    def r(self, o):
        return "H.r"
    @classmethod
    def c(cls):
        return 1
h = H()
m = h.r
print(m == m, m != m, h.r == h.r, h.r != h.r, H().r == H().r)
print(H.c == H.c, H.c != H.c)
class K(H):
    pass
print(K.c == H.c, K.c != H.c)
print(h.r == H.c, h.__init__ == h.__init__, h.__init__ != h.__init__)
print(h.r in [h.r], [h.r, h.c].index(h.c))
class E:
    def __init__(self, n):
        self.n = n
    def __call__(self, *a):
        return "E" + str(self.n)
    def __eq__(self, o):
        print("E.__eq__", self.n)
        return True
class A:
    __radd__ = classmethod(E(1))
class B(A):
    __radd__ = classmethod(E(2))
print(A.__radd__ == B.__radd__, A.__radd__ != A.__radd__)
class A2:
    x = classmethod(E(3))
    y = classmethod(E(4))
print(A2.x == A2.y, A2.x != A2.y)
class F:
    def __call__(self, *a):
        return "F"
    def __eq__(self, o):
        raise KeyError("eq")
class A3:
    x = classmethod(F())
    y = classmethod(F())
try:
    print(A3.x == A3.y)
except KeyError as e:
    print("KeyError", e)
try:
    print(h.r < h.r)
except TypeError as e:
    print("TypeError", e)
l = []
print(l.append == l.append, l.append != l.append, [].append == l.append)
