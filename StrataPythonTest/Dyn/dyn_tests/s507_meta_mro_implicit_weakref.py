# Test: a read of __weakref__ on a class while its mro() runs, which CPython answers with the
# implicit descriptor that type.__new__ put in a user class along the metaclass's MRO
class A:
    pass
class B(type):
    __weakref__ = 5
class M(A, B):
    def mro(cls):
        print(cls.__weakref__ == 5)
        return type.mro(cls)
class C(metaclass=M):
    pass
