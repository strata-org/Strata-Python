# The new base X has the int key 5 in its namespace. Comparing 5 with a str runs no user code, so
# CPython writes the bases, but the model stops with a gap when it makes X: it gaps on every
# namespace key that isn't exactly a str.
X = type("X", (), {"__module__": "__main__", 5: 1})
class A: pass
class C(A): pass
C.__bases__ = (X,)
print("done", [k.__name__ for k in C.__mro__])
