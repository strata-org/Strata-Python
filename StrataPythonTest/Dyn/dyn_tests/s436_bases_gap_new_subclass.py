# A class made over the class inside its metaclass's own mro(), while a write to its __bases__
# runs, stops with a gap.
state = {"go": False, "made": None}
class M(type):
    def mro(cls):
        print("mro", cls.__name__)
        if state["go"] and state["made"] is None:
            state["made"] = 1
            class D(cls): pass
            state["made"] = D
        return type.mro(cls)
class B:
    def f(self): return "B"
class A(B):
    def f(self): return "A"
class C(A, metaclass=M): pass
state["go"] = True
C.__bases__ = (B,)
D = state["made"]
print([k.__name__ for k in C.__mro__])
print([k.__name__ for k in D.__mro__])
print(D().f(), issubclass(D, A))
