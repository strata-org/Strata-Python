# After __add__ or __radd__ (for +), or __mul__ or __rmul__ (for *), is on the MRO of a subclass
# of a built-in sequence and is then deleted, CPython's number slot stays the generic one, so
# l * b calls list.__mul__(l, b) first, which raises. The model reads the class dicts, which no
# longer show it, and calls B.__rmul__. When the right operand's class is a subclass whose
# __rmul__ returns NotImplemented, CPython then calls list.__mul__(l, r), but the model falls
# back to the list's repetition, and the two raise different TypeErrors. Both are a known bug.
def f(self, o):
    return "f"
class B:
    def __radd__(self, o):
        print("B.__radd__")
        return "B+"
    def __rmul__(self, o):
        print("B.__rmul__")
        return "B*"
def run(label, g):
    try:
        print(label, g())
    except TypeError as e:
        print(label, "TypeError", e)
class L(list):
    pass
L.__rmul__ = f
del L.__rmul__
run("list, __rmul__ set and deleted, *:", lambda: L() * B())
class T(tuple):
    pass
T.__radd__ = f
del T.__radd__
run("tuple, __radd__ set and deleted, +:", lambda: T() + B())
class S(str):
    __add__ = f
del S.__add__
run("str, __add__ in the body and deleted, +:", lambda: S("a") + B())
class A:
    __radd__ = f
class M(list, A):
    pass
del A.__radd__
run("list, __radd__ deleted from a base, +:", lambda: M() + B())
class N(list):
    pass
N.__mul__ = f
del N.__mul__
class R(N):
    def __rmul__(self, o):
        print("R.__rmul__")
        return NotImplemented
run("list, __mul__ set and deleted, subclass on the right, *:", lambda: N([1]) * R([2]))
