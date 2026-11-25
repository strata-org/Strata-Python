# A call that omits an argument takes its default, which PyLate v0 doesn't evaluate: b may be
# None, so f() and g() may return the str "s".
def f(b=None):
    return "s" if b is None else 1


def g(b=None):
    if b is not None:
        return 1
    return "s"


r = f()
y = f()
z = y * 2
w = g() * 2
