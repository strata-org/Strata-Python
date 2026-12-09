# A subclass's mro() writes a special name of the class's old base, and the write ends without
# raising, so CPython's update_all_slots makes the slots right.
class A: pass
class B: pass
class C(A): pass
armed = [False]
class M(type):
    def mro(cls):
        if armed[0]:
            armed[0] = False
            A.__add__ = lambda self, o: "A add"
        return type.mro(cls)
class D(C, metaclass=M): pass
armed[0] = True
C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
try:
    print(C() + 1)
except TypeError as e:
    print("TypeError", e)
C.__bases__ = (A,)
print(C() + 1, D() + 1)
