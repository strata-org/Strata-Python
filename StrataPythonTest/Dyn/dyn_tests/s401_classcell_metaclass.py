# Test: type.__new__ fills the __class__ cell that the class body stores as __classcell__, the last
# key of the namespace, and removes the key from the class's own dict
class Meta(type):
    def __new__(m, name, bases, ns):
        print(list(ns)[-1], type(ns["__classcell__"]).__name__)
        try:
            ns["who"](None)
        except NameError as e:
            print("before:", e)
        c = super().__new__(m, name, bases, ns)
        print("after:", ns["who"](None) is c)
        print("__classcell__" in ns, hasattr(c, "__classcell__"))
        return c
class A:
    def f(self):
        return "A"
class B(A, metaclass=Meta):
    y = 1
    def f(self):
        return "B" + super().f()
    def who(self):
        return __class__
print(B().f())
print(B().who() is B)
