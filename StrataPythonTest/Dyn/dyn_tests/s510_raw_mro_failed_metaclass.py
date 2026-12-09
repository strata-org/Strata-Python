# A metaclass F whose own mro() raised at its creation, used as a metaclass: CPython follows F's
# chain of bases, and Dyn stops with a gap.
keep = []
class MM(type):
    def mro(cls):
        if cls.__name__ == "F":
            keep.append(cls)
            raise ValueError("no")
        return type.mro(cls)
try:
    class F(type, metaclass=MM): pass
except ValueError:
    pass
F = keep[0]
try:
    class X(object, metaclass=F): pass
except TypeError as e:
    print("TypeError", e)
