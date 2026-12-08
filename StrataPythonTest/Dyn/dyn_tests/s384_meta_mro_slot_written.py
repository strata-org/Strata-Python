# Test: an mro() that writes a class attribute named like one of the class's slots
class Meta(type):
    def mro(cls):
        cls.x = 5
        return super().mro()
class C(metaclass=Meta):
    __slots__ = ("x",)
print(type(C.__dict__["x"]).__name__, C.x)
c = C()
print(c.x)
try:
    c.x = 1
    print("set", c.x)
except AttributeError as e:
    print("AttributeError", e)
