# Writes to __bases__ that succeed: on a class whose metaclass is a subclass of type, onto a base
# whose metaclass is type; and between two classes whose instances have empty __slots__.
class Meta(type): pass
class A: pass
class D(metaclass=Meta): pass
class E(D): pass
E.__bases__ = (A,)
print([k.__name__ for k in E.__mro__], type(E).__name__, isinstance(E(), A), isinstance(E(), D))

class S1:
    __slots__ = ()
class S2:
    __slots__ = ()
class F(S1):
    __slots__ = ()
F.__bases__ = (S2,)
print([k.__name__ for k in F.__mro__], [k.__name__ for k in F.__bases__], hasattr(F(), "__dict__"))
