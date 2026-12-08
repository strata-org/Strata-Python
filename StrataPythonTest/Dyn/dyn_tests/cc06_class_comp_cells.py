# Class-body comprehensions whose lambdas capture the comprehension variable, where the class
# binds the name too, declares it global, or is at module level.
def binds():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        x = 5
        def m(self):
            return x
    return C.fs[0](), C().m(), C.x
print(binds())

x = 9
def declares_global():
    x = 0
    class C:
        global x
        fs = [lambda: x for x in range(3)]
        def m(self):
            return x
    return C.fs[0](), C().m(), x
print(declares_global())

x = 0
class C:
    fs = [lambda: x for x in range(3)]
    def m(self):
        return x
print(C.fs[0](), C().m())
