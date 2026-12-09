# A subclass whose metaclass has its own mro(): it runs once for the subclass, with the subclass's
# bases, and sees C's new MRO.
calls = []
class M(type):
    def mro(cls):
        calls.append((cls.__name__, [k.__name__ for k in cls.__bases__[0].__mro__]))
        return type.mro(cls)
class A: pass
class B: pass
class C(A): pass
class D(C, metaclass=M): pass
calls.clear()
C.__bases__ = (B,)
print(calls)
print([k.__name__ for k in D.__mro__])
