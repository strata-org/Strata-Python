# Test: __class__ holds the class while it is made: in a function metaclass that calls type(), in
# __set_name__, in __init_subclass__ and in a metaclass's __init__; a class body that raises after
# its cell is made leaves the cell empty for a method it saved
def fmeta(name, bases, ns):
    return type(name, bases, ns)
class G(metaclass=fmeta):
    def f(self):
        return __class__
print(G().f() is G)
class D:
    def __set_name__(self, owner, name):
        print("set_name", owner.who() is owner, name)
class Base:
    def __init_subclass__(cls):
        print("init_subclass", cls.who() is cls)
class H(Base):
    d = D()
    @classmethod
    def who(cls):
        return __class__
class M(type):
    def __init__(cls, name, bases, ns):
        print("init", ns["f"](None) is cls)
class K(metaclass=M):
    def f(self):
        return __class__
saved = []
try:
    class C:
        def f(self):
            return __class__
        def g(self):
            return super().__repr__()
        saved.append(f)
        saved.append(g)
        raise ValueError("x")
except ValueError:
    pass
try:
    saved[0](None)
except NameError as e:
    print(e)
try:
    saved[1](1)
except NameError as e:
    print("super", e)
