# Test: CPython's checks of an mro() result, and a class whose mro() raised
class A: pass
escaped = []
def make(result):
    class Meta(type):
        def mro(cls):
            escaped.append(cls)
            r = result(cls)
            if isinstance(r, Exception):
                raise r
            return r
    try:
        class C(A, metaclass=Meta):
            pass
        print("made", [k.__name__ for k in C.__mro__])
    except Exception as e:
        print(type(e).__name__, e)
make(lambda c: ())
make(lambda c: [])
make(lambda c: 5)
make(lambda c: None)
make(lambda c: (c, 1, object))
make(lambda c: (c, int, object))
make(lambda c: ValueError("no mro"))
make(lambda c: [c, A, object])
class M2(type):
    mro = None
try:
    class D(metaclass=M2):
        pass
except Exception as e:
    print(type(e).__name__, e)
f = escaped[6]
print(f.__name__, f.__mro__ is None, issubclass(f, A), issubclass(f, object))
