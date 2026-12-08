# Test: a type-side lookup on a class whose mro() raised
class A:
    x = 1
escaped = []
class Meta(type):
    def mro(cls):
        escaped.append(cls)
        raise RuntimeError("no mro")
try:
    class C(A, metaclass=Meta):
        pass
except RuntimeError as e:
    print("RuntimeError", e)
F = escaped[0]
print(F.__name__, F.__mro__)
try:
    print(F.x)
except AttributeError as e:
    print("AttributeError", e)
