# CPython's test_mutable_bases_catch_mro_conflict: a subclass's bases have no consistent MRO after
# the write, so the write raises TypeError and changes nothing.
class A(object): pass
class B(object): pass
class C(A, B): pass
class D(A, B): pass
class E(C, D): pass
try:
    C.__bases__ = (B, A)
except TypeError as e:
    print("TypeError", e)
print([k.__name__ for k in C.__bases__], [k.__name__ for k in C.__mro__], [k.__name__ for k in E.__mro__])
