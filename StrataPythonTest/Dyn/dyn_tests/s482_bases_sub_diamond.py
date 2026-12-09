# A class reached by two paths gets its new MRO once per path, in CPython's order.
calls = []
class M(type):
    def mro(cls):
        calls.append(cls.__name__)
        return type.mro(cls)
class A: pass
class A2: pass
class C(A): pass
class E(C, metaclass=M): pass
class F(C, metaclass=M): pass
class D(E, F): pass
calls.clear()
C.__bases__ = (A2,)
print(calls)
print([k.__name__ for k in D.__mro__])
