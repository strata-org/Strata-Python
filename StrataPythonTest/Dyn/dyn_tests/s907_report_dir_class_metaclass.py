# An AttributeError on a class whose metaclass defines __dir__: the suggestion's dir() of the class
# runs M.__dir__.
class M(type):
    def __dir__(cls):
        print("M.__dir__ runs")
        return []
class C(metaclass=M):
    pass
print("before")
C.colour
