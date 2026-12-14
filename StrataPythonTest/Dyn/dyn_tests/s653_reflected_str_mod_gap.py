# The same int as __rmod__ of two str subclasses: str's own % goes first, as in CPython, and the
# model stops with a gap where it formats with a str subclass's format.
class S(str):
    __rmod__ = 7
class T(S):
    __rmod__ = 7
try:
    print(S("a%s") % T("b"))
except TypeError as e:
    print("TypeError", e)
