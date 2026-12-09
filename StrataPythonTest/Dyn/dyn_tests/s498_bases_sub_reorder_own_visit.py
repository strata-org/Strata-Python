# A metaclass's mro() that reorders the classes of a subclass D is accepted at the write's own visit
# of D during C.__bases__ = (B,), and D's new MRO gives its hash.
calls = []
class M(type):
    def mro(cls):
        m = type.mro(cls)
        if cls.__name__ == "D":
            r = [cls, X] + [k for k in m[1:] if k is not X]
            calls.append([k.__name__ for k in r])
            return r
        return m
class A: pass
class B: pass
class X: pass
class C(A): pass
class D(C, X, metaclass=M): pass
calls.clear()
C.__bases__ = (B,)
print(calls)
print([k.__name__ for k in D.__mro__])
B.__hash__ = lambda self: 5
print(hash(D()))
