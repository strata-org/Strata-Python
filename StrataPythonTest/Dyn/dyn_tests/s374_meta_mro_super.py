# Test: a metaclass's mro() reorders the list that type.mro gives through super()
calls = []
class P:
    def g(self): return "P"
class Q:
    def g(self): return "Q"
    def __init_subclass__(cls, **kw):
        calls.append(("init_subclass Q", cls.__name__))
class D:
    def __set_name__(self, owner, name):
        calls.append(("set_name", owner.__name__, name))
class Meta(type):
    def mro(cls):
        calls.append(("mro", cls.__name__))
        m = super().mro()
        if cls.__name__ == "C":
            m[1], m[2] = m[2], m[1]
        return m
class C(P, Q, metaclass=Meta):
    d = D()
print(calls)
print([k.__name__ for k in C.__mro__], C().g())
class E(C):
    pass
print([k.__name__ for k in E.__mro__], E().g())
