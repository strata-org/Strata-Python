# Test: a write of cls.__weakref__ while the metaclass's mro() runs, where CPython finds the
# __weakref__ descriptor of the metaclass's user base A
class A:
    pass
class M(A, type):
    def mro(cls):
        try:
            cls.__weakref__ = 1
            print("written")
        except AttributeError as e:
            print("AttributeError", e)
        return type.mro(cls)
class C(metaclass=M):
    pass
