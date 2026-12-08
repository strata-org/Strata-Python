# Test: the built-in type.mro, called on classes and on other values
class A: pass
class B(A): pass
print([k.__name__ for k in B.mro()], [k.__name__ for k in int.mro()])
print(type(B.mro()).__name__, B.mro() is B.mro())
for f in (lambda: type.mro(5), lambda: type.mro()):
    try:
        f()
    except TypeError as e:
        print("TypeError", e)
class X: pass
class Y(X): pass
class Z(X): pass
class D(Y, Z): pass
print([k.__name__ for k in D.mro()], D.mro() == list(D.__mro__))
class M(type):
    def via_super(cls):
        return super().mro()
class C(D, metaclass=M): pass
print([k.__name__ for k in C.mro()], [k.__name__ for k in M.mro(C)])
print([k.__name__ for k in C.via_super()])
print([k.__name__ for k in bool.mro()], [k.__name__ for k in type.mro(type)])
for f in (lambda: M.mro(), lambda: type.mro(5, x=1)):
    try:
        f()
    except TypeError as e:
        print("TypeError", e)
# The message of a wrong call names the method by the form of the call.
try:
    B.mro(1)
except TypeError as e:
    print("TypeError", e)
