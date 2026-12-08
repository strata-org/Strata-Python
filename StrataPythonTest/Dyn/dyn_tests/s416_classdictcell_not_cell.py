# Test: a class body that writes __classdictcell__ beside a method that uses __class__: CPython 3.12
# fills the __class__ cell, then raises TypeError, so a saved method sees a class that was never
# made ready; the model stops with a gap
saved = []
try:
    class A:
        __classdictcell__ = 1
        def f(self):
            return __class__
        saved.append(f)
except TypeError as e:
    print("TypeError", e)
print(saved[0](None))
