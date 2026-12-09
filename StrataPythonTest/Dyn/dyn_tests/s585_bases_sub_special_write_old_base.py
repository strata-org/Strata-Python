# A subclass's mro() writes a special name of the class's old base, then raises: CPython has
# recomputed the class's type slot along its new MRO, and the undone write leaves it so.
class A: pass
class B: pass
class C(A): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0]:
            armed[0] = False
            A.__add__ = lambda self, o: "A add"
            raise ValueError("boom")
        return type.mro(cls)
class D(C, metaclass=M): pass
armed[0] = True
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("ValueError", e)
print([k.__name__ for k in C.__mro__])
try:
    print(C() + 1)
except TypeError as e:
    print("TypeError", e)
