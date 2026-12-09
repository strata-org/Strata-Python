# A subclass D that no name refers to any more, but that the collector hasn't removed yet, is
# still linked under C, so a write to C.__bases__ runs D's metaclass's mro().
class M(type):
    def mro(cls):
        print("mro of", cls.__name__)
        return type.mro(cls)
class A: pass
class B: pass
class C(A): pass
def make():
    class D(C, metaclass=M): pass
make()
print("write")
C.__bases__ = (B,)
