# A subclass's mro() writes a special name of a class with no recomputed class below it, then
# raises: that class's type slot follows the new value.
class A: pass
class B: pass
class Y: pass
class C(A): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0]:
            armed[0] = False
            Y.__add__ = lambda self, o: "Y add"
            raise ValueError("boom")
        return type.mro(cls)
class D(C, metaclass=M): pass
armed[0] = True
try:
    C.__bases__ = (B,)
except ValueError as e:
    print("ValueError", e)
print([k.__name__ for k in C.__mro__], Y() + 1)
