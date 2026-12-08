# Test: a write of a special attribute to a class whose mro() raised
calls = []
escaped = []
class Meta(type):
    def mro(cls):
        calls.append(cls.__name__)
        escaped.append(cls)
        raise RuntimeError("no mro")
try:
    class C(metaclass=Meta):
        pass
except RuntimeError as e:
    print("RuntimeError", e)
F = escaped[0]
print(len(calls))
F.__eq__ = lambda s, o: True
print(len(calls), "__eq__" in F.__dict__)
