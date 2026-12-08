# Test: a deletion of cls.__weakref__ while the metaclass's mro() runs, where CPython finds the
# __weakref__ descriptor of the metaclass's user base A before B's entry
class A:
    pass
class B(type):
    __weakref__ = 5
class M(A, B):
    def mro(cls):
        try:
            del cls.__weakref__
            print("deleted")
        except AttributeError as e:
            print("AttributeError", e)
        return type.mro(cls)
class C(metaclass=M):
    pass
