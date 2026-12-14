# a + b with b's class a proper subclass of a's, both with dunders of their own: b's reflected
# dunder goes first only if reading it on the two classes gives values that differ by !=
# (CPython's method_is_overloaded).
def show(label, f):
    try:
        print(label, f())
    except Exception as e:
        print(label, type(e).__name__, e)

# The same int in both classes, one int that the subclass inherits, and two equal ints that are two
# objects, set after the classes are made.
class A1:
    def __add__(self, o):
        print("A1.__add__")
        return NotImplemented
    __radd__ = 5
class B1(A1):
    __radd__ = 5
show("ints", lambda: A1() + B1())
class A2:
    def __add__(self, o):
        return 1
class B2(A2):
    pass
A2.__radd__ = 5
show("inherited int", lambda: A2() + B2())
B2.__radd__ = int("100000")
A2.__radd__ = int("100000")
show("equal ints", lambda: A2() + B2())

# A user __ne__ decides, and its result's truth.
class T:
    def __bool__(self):
        print("T.__bool__")
        return False
class E:
    def __ne__(self, o):
        print("E.__ne__")
        return T()
    def __call__(self, o):
        print("E.__call__")
        return "E"
class A3:
    def __add__(self, o):
        print("A3.__add__")
        return NotImplemented
    __radd__ = E()
class B3(A3):
    __radd__ = E()
show("user ne", lambda: A3() + B3())

# The values that the reads give: a staticmethod's function, a classmethod bound to each class,
# a metaclass property, a user descriptor's __get__(None, cls), a metaclass __getattr__.
def r(o):
    print("r")
    return "r"
def rc(cls, o):
    print("rc", cls.__name__)
    return "rc"
class A4:
    def __add__(self, o):
        print("A4.__add__")
        return NotImplemented
    __radd__ = staticmethod(r)
class B4(A4):
    __radd__ = staticmethod(r)
show("staticmethods", lambda: A4() + B4())
class A5:
    def __add__(self, o):
        print("A5.__add__")
        return NotImplemented
    __radd__ = classmethod(rc)
class B5(A5):
    pass
show("inherited classmethod", lambda: A5() + B5())
class M6(type):
    @property
    def __radd__(cls):
        print("M6.__radd__ read for", cls.__name__)
        return r
class A6(metaclass=M6):
    def __add__(self, o):
        print("A6.__add__")
        return NotImplemented
    def __radd__(self, o):
        return "A6.r"
class B6(A6):
    def __radd__(self, o):
        print("B6.__radd__")
        return "B6.r"
show("metaclass property", lambda: A6() + B6())
class G:
    def __get__(self, obj, typ):
        print("G.__get__", obj is None, typ.__name__)
        def f(o):
            return "f"
        return f
class A7:
    def __add__(self, o):
        print("A7.__add__")
        return NotImplemented
    __radd__ = G()
class B7(A7):
    pass
show("descriptor", lambda: A7() + B7())
class M8(type):
    def __getattr__(cls, name):
        print("M8.__getattr__", cls.__name__, name)
        raise AttributeError(name)
class A8(metaclass=M8):
    def __add__(self, o):
        print("A8.__add__")
        return "A8"
class B8(A8):
    pass
show("metaclass getattr", lambda: A8() + B8())

# Two distinct functions, and the same class on both sides.
class A9:
    def __add__(self, o):
        print("A9.__add__")
        return NotImplemented
    def __radd__(self, o):
        return "A9.r"
class B9(A9):
    def __radd__(self, o):
        print("B9.__radd__")
        return "B9.r"
show("functions", lambda: A9() + B9())
show("same class", lambda: A5() + A5())

# A reflected dunder that raises AttributeError or another exception when it is read, a user
# __ne__ that raises, % of str subclasses, the other operators, and a left class whose slot is
# int's.
class M13(type):
    @property
    def __radd__(cls):
        print("M13.__radd__ read for", cls.__name__)
        if cls.__name__ == "B13":
            raise AttributeError("no")
        raise ValueError("boom")
class A13(metaclass=M13):
    def __add__(self, o):
        print("A13.__add__")
        return "A13"
class B13(A13):
    pass
class C13(A13):
    pass
show("read raises AttributeError", lambda: A13() + B13())
show("read raises ValueError", lambda: A13() + C13())
class F:
    def __ne__(self, o):
        raise KeyError("ne")
class A14:
    def __add__(self, o):
        return "A14"
    __radd__ = F()
class B14(A14):
    __radd__ = F()
show("ne raises", lambda: A14() + B14())
class S1(str):
    __rmod__ = 7
class S2(S1):
    def __rmod__(self, o):
        print("S2.__rmod__")
        return "S2.r"
show("str %", lambda: S1("a%s") % S2("b"))
class A10:
    def __iadd__(self, o):
        return NotImplemented
    def __add__(self, o):
        return "A10+"
    __radd__ = 5
    def __divmod__(self, o):
        return "A10 divmod"
    __rdivmod__ = 6
    def __pow__(self, o):
        return "A10 pow"
    __rpow__ = 7
    def __matmul__(self, o):
        return "A10 @"
    __rmatmul__ = 8
class B10(A10):
    __radd__ = 5
    __rdivmod__ = 6
    __rpow__ = 7
    __rmatmul__ = 8
def iadd():
    a = A10()
    a += B10()
    return a
show("+=", iadd)
show("divmod", lambda: divmod(A10(), B10()))
show("**", lambda: A10() ** B10())
show("@", lambda: A10() @ B10())
class C11(int):
    pass
class D11(C11):
    __radd__ = E()
show("int slot", lambda: C11(1) + D11(2))
class A12(int):
    def __add__(self, o):
        print("A12.__add__")
        return "A12"
class B12(A12):
    __add__ = int.__add__
    __radd__ = int.__radd__
show("int slot again", lambda: A12(1) + B12(2))

# One bound method object in both classes, and one method read twice: equal by !=.
class H:
    def r(self, o):
        print("H.r")
        return "H.r"
m = H().r
class A15:
    def __add__(self, o):
        print("A15.__add__")
        return NotImplemented
    __radd__ = m
class B15(A15):
    __radd__ = m
show("one bound method", lambda: A15() + B15())
h = H()
class A16:
    def __add__(self, o):
        print("A16.__add__")
        return NotImplemented
    __radd__ = h.r
class B16(A16):
    __radd__ = h.r
show("one method read twice", lambda: A16() + B16())

# The left class has no __radd__ at all: the right one's goes first.
class A17:
    def __add__(self, o):
        print("A17.__add__")
        return NotImplemented
class B17(A17):
    def __radd__(self, o):
        print("B17.__radd__")
        return "B17"
show("left missing", lambda: A17() + B17())

# Both classes read type's own __ror__, bound to each class: they differ, and B18 has no __ror__.
class A18:
    def __or__(self, o):
        print("A18.__or__")
        return "A18|"
class B18(A18):
    pass
show("type's own __ror__", lambda: A18() | B18())

# A list subclass whose + finds only list's slot: its number slot is empty, so the right
# operand's dunder runs with no read of the classes.
class G:
    def __get__(self, obj, typ):
        print("G.__get__", obj is None, typ.__name__)
        return lambda o: "g"
class L19(list):
    pass
class R19(L19):
    __radd__ = G()
show("list subclass", lambda: L19() + R19())
class L20(list):
    x = 1
class R20(L20):
    def __add__(self, o):
        print("R20.__add__")
        return "R20"
show("list subclass concat", lambda: L20([1]) + R20([2]))

# Two classmethods around callable objects: != of the two bound methods runs the functions' ==.
class E21:
    def __init__(self, n):
        self.n = n
    def __call__(self, *a):
        print("call", self.n)
        return "E21." + str(self.n)
    def __eq__(self, o):
        print("E21.__eq__", self.n)
        return True
class A21:
    def __add__(self, o):
        print("A21.__add__")
        return NotImplemented
    __radd__ = classmethod(E21(1))
class B21(A21):
    __radd__ = classmethod(E21(2))
show("classmethods of callables", lambda: A21() + B21())

# Number wrappers on classes with no built-in sequence on their MRO: generic slots.
class A22:
    __add__ = int.__add__
class B22(A22):
    def __radd__(self, o):
        print("B22.__radd__")
        return "B22"
show("int's wrapper on a plain class", lambda: A22() + B22())
class C22:
    __mul__ = list.__mul__
class D22(C22):
    def __rmul__(self, o):
        print("D22.__rmul__")
        return "D22"
show("list's wrapper on a plain class", lambda: C22() * D22())

# A slot wrapper stored under another name: int's __add__ as __radd__ makes C23's slot generic, so
# the two classes' __radd__ are compared, and E.__ne__ runs.
class C23(int):
    __radd__ = int.__add__
class D23(C23):
    __radd__ = E()
show("wrapper under another name", lambda: C23(1) + D23(2))

# Slots that CPython sets from a class's history, generic or empty, where both give the same
# order: the right class has no __radd__, or it has one and the left class has none.
class M24:
    def __add__(self, o):
        print("M24.__add__", type(o).__name__)
        return "M24"
class B24(list, M24):
    pass
show("history on the right, no __radd__", lambda: M24() + B24())
class C24(B24):
    def __radd__(self, o):
        print("C24.__radd__")
        return "C24"
show("history on the left, __radd__ on the right", lambda: B24() + C24())
def f24(self, o):
    return "f24"
class L24(list):
    pass
L24.__add__ = f24
del L24.__add__
class R24(L24):
    pass
show("deleted __add__ on the left, no __radd__", lambda: L24([1]) + R24([2]))
class S24(L24):
    def __radd__(self, o):
        print("S24.__radd__")
        return "S24"
show("deleted __add__ on the left, __radd__ on the right", lambda: L24([1]) + S24([2]))
class P24(list):
    pass
P24.__mul__ = f24
del P24.__mul__
class Q24(P24):
    def __rmul__(self, o):
        print("Q24.__rmul__")
        return "Q24"
show("deleted __mul__ on the left, __rmul__ on the right", lambda: P24([1]) * Q24([2]))
class SM24(L24):
    @staticmethod
    def __radd__(o):
        print("SM24.__radd__")
        return "SM24"
show("staticmethod __radd__ on the right", lambda: L24([1]) + SM24([2]))
class CM24(L24):
    @classmethod
    def __radd__(cls, o):
        print("CM24.__radd__")
        return "CM24"
show("classmethod __radd__ on the right", lambda: L24([1]) + CM24([2]))
class PR24(L24):
    @property
    def __radd__(self):
        print("PR24.__radd__ get")
        return lambda o: "PR24"
show("property __radd__ on the right", lambda: L24([1]) + PR24([2]))
class Meta24(type):
    pass
class LM24(list, metaclass=Meta24):
    pass
LM24.__add__ = f24
del LM24.__add__
class RM24(LM24):
    def __radd__(self, o):
        print("RM24.__radd__")
        return "RM24"
show("a metaclass that reads as type does", lambda: LM24([1]) + RM24([2]))
class LEN24(L24):
    __radd__ = len
show("built-in function __radd__ on the right", lambda: L24([1]) + LEN24([2, 3]))
class SLEN24(L24):
    __radd__ = staticmethod(len)
show("staticmethod of a built-in __radd__ on the right", lambda: L24([1]) + SLEN24([2, 3]))
class GA24(type):
    def __getattr__(cls, name):
        print("GA24.__getattr__", name)
        raise AttributeError(name)
class LGA24(list):
    pass
LGA24.__add__ = f24
del LGA24.__add__
class RGA24(LGA24, metaclass=GA24):
    def __radd__(self, o):
        print("RGA24.__radd__")
        return "RGA24"
show("__getattr__ on the right's metaclass, which finds __radd__", lambda: LGA24([1]) + RGA24([2]))
class LGM24(list, metaclass=GA24):
    pass
LGM24.__mul__ = f24
del LGM24.__mul__
class RGM24(LGM24):
    def __rmul__(self, o):
        print("RGM24.__rmul__")
        return "RGM24"
show("__getattr__ on both metaclasses, *, both find __rmul__", lambda: LGM24([1]) * RGM24([2]))
