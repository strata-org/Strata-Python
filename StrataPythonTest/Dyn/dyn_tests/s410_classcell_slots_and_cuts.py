# Test: a __slots__ name __classcell__ doesn't conflict with the class body's key; the messages of
# the cell checks cut each repr at 200 characters, as CPython's %.200R does; nor does a __slots__
# name __classdictcell__, so the class body's __classdictcell__ = 1 reaches its cell check
class S:
    __slots__ = ("__classcell__",)
    def f(self):
        return __class__
print(S().f() is S)
class M(type):
    def __repr__(cls):
        return "R" * 250
class X(metaclass=M):
    pass
try:
    type("Y", (), {"__classcell__": X(), "__module__": "__main__"})
except TypeError as e:
    s = str(e)
    print(len(s), s[:44])
class Meta(type):
    def __new__(m, name, bases, ns):
        ns.pop("__classcell__")
        return super().__new__(m, name, bases, ns)
    def __repr__(cls):
        return "Q" * 300
try:
    class N(metaclass=Meta):
        def f(self):
            return __class__
except RuntimeError as e:
    s = str(e)
    print(len(s), s.count("Q"))
try:
    class A:
        __slots__ = ("__classdictcell__",)
        __classdictcell__ = 1
except TypeError as e:
    print(e)
