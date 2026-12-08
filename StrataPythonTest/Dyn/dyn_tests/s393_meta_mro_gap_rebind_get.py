# Test: a metaclass's mro() that replaces the metaclass's mro with a property while it runs
class M(type):
    def mro(cls):
        print("mro runs")
        M.mro = property(lambda c: (print("getter runs"), lambda: ())[1])
        return type.mro(cls)
class C(metaclass=M):
    pass
print([k.__name__ for k in C.__mro__])
