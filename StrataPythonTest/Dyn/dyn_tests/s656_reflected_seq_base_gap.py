# A list subclass whose * finds list's slot, with a user base after list that has __mul__: CPython's
# number slot depends on whether the base had __mul__ when the class was made, which the class dicts
# don't show. Mixin() * L() calls list.__rmul__ first only when that slot is generic: a gap.
class Mixin:
    def __mul__(self, o):
        print("Mixin.__mul__")
        return NotImplemented
class L(list, Mixin):
    pass
try:
    print(Mixin() * L())
except TypeError as e:
    print("TypeError", e)
