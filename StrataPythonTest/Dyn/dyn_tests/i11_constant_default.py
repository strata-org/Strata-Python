# A constant default. CPython 3.12 evaluates a default once, at the def, so every call gets the
# same object and f() is f() is True. The translation evaluates it at the def too, but the
# semantics stops with a gap at the is, since an int is an immediate value.
def f(a=1000):
    return a

print(f() is f())
