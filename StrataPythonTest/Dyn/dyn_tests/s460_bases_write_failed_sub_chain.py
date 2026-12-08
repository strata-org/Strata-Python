# issubclass of a class whose mro() raised, over a class whose __bases__ write is running: the
# walk follows the class's new bases, although its MRO is still the old one.
keep = []
armed = [False]
class U: pass
class Y2: pass
class Y1(Y2): pass
class Y(Y1): pass
class M(type):
    def mro(cls):
        if cls.__name__ == "R":
            keep.append(cls)
            raise ValueError("no")
        if cls.__name__ == "X" and armed[0]:
            armed[0] = False
            print("during the write:", issubclass(keep[0], U), issubclass(keep[0], Y2))
        return type.mro(cls)
class A: pass
class X(A, metaclass=M): pass
try:
    class R(X): pass
except ValueError as e:
    print("ValueError", e)
print("before the write:", issubclass(keep[0], U), issubclass(keep[0], A))
armed[0] = True
X.__bases__ = (Y,)
print([k.__name__ for k in X.__mro__])
print("after the write:", issubclass(keep[0], Y2), issubclass(keep[0], A))
