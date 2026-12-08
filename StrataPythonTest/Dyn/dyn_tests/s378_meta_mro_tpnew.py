# Test: a class whose MRO puts a base's __new__ first, and object.__new__'s safety check
class Q:
    def __new__(c, *a):
        return object.__new__(c)
class B2(dict, Q):
    pass
class M2(type):
    def mro(cls):
        return (cls, B2, Q, dict, object)
class C2(B2, metaclass=M2):
    pass
print([k.__name__ for k in C2.__mro__])
try:
    C2()
except TypeError as e:
    print("TypeError", e)
try:
    object.__new__(C2)
except TypeError as e:
    print("TypeError", e)
