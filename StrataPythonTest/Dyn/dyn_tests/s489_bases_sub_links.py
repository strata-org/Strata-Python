# After a write, the subclass links follow the new bases: a second write on C's old base doesn't
# visit C's subtree, and a write on the new base does.
calls = []
class M(type):
    def mro(cls):
        calls.append(cls.__name__)
        return type.mro(cls)
class A0: pass
class A(A0): pass
class B0: pass
class B(B0): pass
class Z0: pass
class C(A): pass
class D(C, metaclass=M): pass
class E(C, metaclass=M): pass
calls.clear()
C.__bases__ = (B,)
print(calls)
calls.clear()
A.__bases__ = (Z0,)
print(calls)
calls.clear()
B.__bases__ = (Z0,)
print(calls, [k.__name__ for k in D.__mro__])
