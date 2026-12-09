# Inside X's metaclass's mro() during X.__bases__ = (Y,), whose chain of bases is longer than X's
# old one: issubclass of a class R whose mro() raised, over a subclass Z of X that the write hasn't
# visited yet, follows R's chain of bases, and issubclass of Z reads Z's old MRO. Both again after
# the write.
keep = []
armed = [False]
class U: pass
class Y3: pass
class Y2(Y3): pass
class Y1(Y2): pass
class Y(Y1): pass
class M(type):
    def mro(cls):
        if cls.__name__ == "R":
            keep.append(cls)
            raise ValueError("no")
        if cls.__name__ == "X" and armed[0]:
            armed[0] = False
            print("in X's mro:", issubclass(keep[0], Y3), issubclass(keep[0], U), issubclass(Z, Y3), issubclass(Z, A))
        return type.mro(cls)
class A: pass
class X(A, metaclass=M): pass
class Z(X): pass
try:
    class R(Z): pass
except ValueError as e:
    print("ValueError", e)
armed[0] = True
X.__bases__ = (Y,)
print([k.__name__ for k in Z.__mro__])
print("after:", issubclass(keep[0], Y3), issubclass(keep[0], A), issubclass(Z, Y3))
