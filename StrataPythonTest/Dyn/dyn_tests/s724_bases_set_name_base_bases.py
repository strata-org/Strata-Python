# A __set_name__ writes the __bases__ of A while its subclass C is created. CPython looks up
# __init_subclass__ along C's MRO as it is after the __set_name__ calls, and calls X's hook.
class X:
    def __init_subclass__(cls): print('X hook', cls.__name__)
class Y: pass
class A(Y): pass
class D:
    def __set_name__(self, owner, name): A.__bases__ = (X,)
class C(A):
    d = D()
print([k.__name__ for k in C.__mro__])
