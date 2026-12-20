# The errors of object.__init_subclass__ format the class's __qualname__ with str(): when that is an
# instance of a subclass of str whose __str__ raises AttributeError, CPython names the method by its
# repr, which the model doesn't do yet: it stops with a gap.
class S(str):
    def __str__(self):
        print("S.__str__")
        raise AttributeError("from str")
class M(type):
    def __getattribute__(cls, name):
        print("M.__getattribute__", name)
        return S("SUBQ")
class C(metaclass=M):
    pass
try:
    class D(C, k=1):
        pass
except Exception as e:
    print(type(e).__name__)
