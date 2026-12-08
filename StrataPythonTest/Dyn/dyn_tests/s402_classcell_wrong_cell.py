# Test: __build_class__ checks the __class__ cell after the metaclass: CPython's RuntimeError when
# the metaclass drops __classcell__, and its TypeError when it gives the cell to another class
class Drop(type):
    def __new__(m, name, bases, ns):
        rest = {k: v for k, v in ns.items() if k != "__classcell__"}
        return super().__new__(m, name, bases, rest)
try:
    class B(metaclass=Drop):
        def f(self):
            return __class__
except RuntimeError as e:
    print(e)
class Swap(type):
    def __new__(m, name, bases, ns):
        type("X", (), {"__classcell__": ns["__classcell__"], "__module__": "__main__"})
        rest = {k: v for k, v in ns.items() if k != "__classcell__"}
        return super().__new__(m, name, bases, rest)
try:
    class H(metaclass=Swap):
        def f(self):
            return __class__
except TypeError as e:
    print(e)
