# Test: the cell that a class body stores as __classcell__ is the one in its methods' __closure__,
# empty until type.__new__ fills it; type() fills a closure's cell given as __classcell__ too
class Meta(type):
    def __new__(m, name, bases, ns):
        cell = ns["f"].__closure__[0]
        print(cell is ns["__classcell__"], cell is ns["who"].__closure__[0])
        try:
            cell.cell_contents
        except ValueError as e:
            print("before:", e)
        c = super().__new__(m, name, bases, ns)
        print("after:", cell.cell_contents is c)
        return c
class A:
    def f(self):
        return "A"
class B(A, metaclass=Meta):
    def f(self):
        return "B" + super().f()
    def who(self):
        return __class__
print(B().f(), B.f.__closure__[0].cell_contents is B)
def outer():
    x = None
    def get():
        return x
    return get
g = outer()
X = type("X", (), {"__classcell__": g.__closure__[0], "__module__": "__main__"})
print(g() is X)
