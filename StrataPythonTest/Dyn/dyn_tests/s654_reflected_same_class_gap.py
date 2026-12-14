# The same str subclass on both sides of %: no reflected dunder goes first, so str's own % formats,
# and the model stops with a gap where it formats with a str subclass's format.
class S(str):
    __rmod__ = 7
try:
    print(S("a%s") % S("b"))
except TypeError as e:
    print("TypeError", e)
