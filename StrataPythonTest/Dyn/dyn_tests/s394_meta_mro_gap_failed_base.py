# Test: a class whose base is a class whose mro() raised
escaped = []
class Meta(type):
    def mro(cls):
        escaped.append(cls)
        if len(escaped) == 1:
            raise RuntimeError("no mro")
        return type.mro(cls)
try:
    class C(metaclass=Meta):
        pass
except RuntimeError as e:
    print("RuntimeError", e)
F = escaped[0]
class E(F, metaclass=Meta):
    pass
print(E.__mro__ is not None, len(escaped))
