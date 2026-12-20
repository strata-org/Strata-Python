# The first dunder of a binary operator assigns the right operand's __class__ to a class with a
# reflected dunder: CPython raises TypeError, because it read the right operand's slot before the
# first call. The model doesn't model a write to __class__ yet, so it stops with a gap there.
class B:
    pass
class C:
    def __rsub__(self, o):
        return "C.__rsub__"
class A:
    def __sub__(self, o):
        o.__class__ = C
        return NotImplemented
try:
    print(A() - B())
except TypeError as e:
    print("TypeError", e)
