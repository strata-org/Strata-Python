# A list subclass T after a base that has __mul__ and __rmul__, and a subclass U of T that puts
# list's own __mul__ and __rmul__ back: CPython's number slot of U depends on the classes' history,
# which the class dicts don't show, and T's __rmul__ is the base's function, not list's slot
# wrapper: a gap.
class P:
    def __mul__(self, o):
        print("P.__mul__")
        return "P"
    def __rmul__(self, o):
        print("P.__rmul__")
        return "Pr"
class T(P, list):
    pass
class U(T):
    __mul__ = list.__mul__
    __rmul__ = list.__rmul__
try:
    print(T([1]) * U([2]))
except TypeError as e:
    print("TypeError", e)
