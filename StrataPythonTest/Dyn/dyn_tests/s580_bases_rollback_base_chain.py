# issubclass of a class R whose mro() raised walks R's chain of bases, R, X, then X's base. During
# X.__bases__ = (Y,), X's base is Y; the write raises in X's mro(), and X's base is A again.
keep = []
armed = [False]
class Y: pass
class A: pass
class M(type):
    def mro(cls):
        if cls.__name__ == "R":
            keep.append(cls)
            raise ValueError("no")
        if cls.__name__ == "X" and armed[0]:
            armed[0] = False
            print("during the write:", issubclass(keep[0], Y), issubclass(keep[0], A))
            raise KeyError("x")
        return type.mro(cls)
class X(A, metaclass=M): pass
try:
    class R(X): pass
except ValueError as e:
    print("ValueError", e)
armed[0] = True
try:
    X.__bases__ = (Y,)
except KeyError as e:
    print("KeyError", e)
print([k.__name__ for k in X.__mro__], [k.__name__ for k in X.__bases__])
print("after the rollback:", issubclass(keep[0], Y), issubclass(keep[0], A))
