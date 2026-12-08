# Test: an mro() result that doesn't start with the class
class A:
    pass
class Meta(type):
    def mro(cls):
        return (A, cls, object)
print("before")
class C(metaclass=Meta):
    pass
print([k.__name__ for k in C.__mro__])
