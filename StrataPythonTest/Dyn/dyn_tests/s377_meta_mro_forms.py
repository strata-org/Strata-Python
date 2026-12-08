# Test: the forms of a metaclass's mro attribute, and an mro result that is a tuple subclass
class A: pass
class B: pass
def attempt(label, meta):
    try:
        class C(A, B, metaclass=meta):
            pass
        print(label, [k.__name__ for k in C.__mro__])
    except Exception as e:
        print(label, type(e).__name__, e)
class MStatic(type):
    @staticmethod
    def mro():
        return ()
attempt("staticmethod", MStatic)
class MClass(type):
    @classmethod
    def mro(mcls):
        return (mcls, object)
attempt("classmethod", MClass)
class Callable:
    def __call__(self):
        return ()
class MCall(type):
    mro = Callable()
attempt("callable object", MCall)
class MRaise(type):
    @property
    def mro(cls):
        raise KeyError("no mro here")
attempt("raising property", MRaise)
class T(tuple):
    def __iter__(self):
        return iter((self[0], B, A, object))
class MTuple(type):
    def mro(cls):
        return T((cls, A, B, object))
attempt("tuple subclass", MTuple)
class MProp(type):
    @property
    def mro(cls):
        return lambda: (cls, B, A, object)
attempt("property", MProp)
