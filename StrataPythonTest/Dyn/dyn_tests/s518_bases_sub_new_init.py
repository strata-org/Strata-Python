# After the write, CPython keeps a subclass's old tp_new, which raises for an argument that a class
# made with the same bases accepts. Dyn stops with a gap at the write.
class U:
    def __new__(cls, *a):
        return object.__new__(cls)
class T(U): pass
class W:
    __new__ = object.__new__
class T2: pass
class C(T, W):
    def __init__(self, x): self.x = x
class Fresh(T2, W):
    def __init__(self, x): self.x = x
print("before:", C(1).x)
C.__bases__ = (T2, W)       # first __new__: U's function before, W's object.__new__ after
for k in (C, Fresh):
    try:
        print(k.__name__, "ok", k(1).x)
    except TypeError as e:
        print(k.__name__, "TypeError", e)
