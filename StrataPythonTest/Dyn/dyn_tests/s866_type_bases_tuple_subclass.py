# type() with bases that are an instance of a subclass of tuple: CPython keeps that instance as the
# class's __bases__, which the model doesn't do yet: it stops with a gap, after the checks of the
# class name.
class T(tuple):
    pass
class B:
    pass
try:
    type(5, T((B,)), {})
except TypeError as e:
    print(e)
X = type("X", T((B,)), {"__module__": "m"})
print(type(X.__bases__).__name__)
