# The new bases of C have a C3 order, but E's recomputation has none. CPython's error message
# hashes the classes with the metaclass's __hash__, which raises ValueError. The model stops with a
# gap.
armed = []
class Meta(type):
    def __hash__(cls):
        if armed:
            print('hash lookup')
            raise ValueError('from hash')
        return 1
class A(metaclass=Meta): pass
class B(metaclass=Meta): pass
class C(A, B): pass
class D(A, B): pass
class E(C, D): pass
armed.append(True)
try:
    C.__bases__ = (B, A)
except Exception as e:
    print(type(e).__name__, str(e))
print(C.__bases__[0] is A, E.__mro__[3] is A)
