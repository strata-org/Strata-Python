# A metaclass's __new__ that gives type.__new__ bases that are an instance of a subclass of tuple:
# CPython keeps that instance as the class's __bases__, which the model doesn't do yet: it stops
# with a gap.
class T(tuple):
    pass
class M(type):
    def __new__(mcls, name, bases, ns):
        print("M.__new__", name)
        return super().__new__(mcls, name, T(bases), ns)
class B:
    pass
class C(B, metaclass=M):
    pass
print(type(C.__bases__).__name__, C.__bases__)
