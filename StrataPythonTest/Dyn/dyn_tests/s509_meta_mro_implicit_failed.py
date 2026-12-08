# Test: a read of __weakref__ on a class whose mro() raised, where a property of the metaclass's
# base comes after the implicit descriptor that type.__new__ put in a user class
class A:
    pass
class B(type):
    @property
    def __weakref__(cls):
        return 5
escaped = []
class M(A, B):
    def mro(cls):
        escaped.append(cls)
        raise ValueError("no mro")
try:
    class C(metaclass=M):
        pass
except ValueError as e:
    print("ValueError", e)
print(escaped[0].__weakref__ == 5)
