# Test: an mro() result whose non-class item has a type name longer than CPython's error shows
Long = type("L" * 600, (), {"__module__": "m"})
class Meta(type):
    def mro(cls):
        return (cls, Long(), object)
try:
    class C(metaclass=Meta):
        pass
except TypeError as e:
    print("TypeError", len(str(e)))
