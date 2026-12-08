# A class made over the class while tuple() reads the result of its metaclass's own mro(), during
# a write to its __bases__, stops with a gap.
state = {"go": False, "made": None}
class R:
    def __init__(self, items, cls):
        self.items = items
        self.cls = cls
    def __iter__(self):
        if state["go"] and state["made"] is None:
            state["made"] = 1
            state["made"] = type(self.cls)("D", (self.cls,), {"__module__": "m"})
        return iter(self.items)
class M(type):
    def mro(cls):
        return R(type.mro(cls), cls)
class B:
    def f(self): return "B"
class A(B):
    def f(self): return "A"
class C(A, metaclass=M): pass
state["go"] = True
print("before")
C.__bases__ = (B,)
D = state["made"]
print([k.__name__ for k in D.__mro__])
print(D().f())
