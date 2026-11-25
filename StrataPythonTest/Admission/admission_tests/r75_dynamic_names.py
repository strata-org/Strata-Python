# dir() without an argument lists the local names (dynamic-code), and a function's __defaults__,
# __kwdefaults__ and __code__ may not be read, written or deleted (CGEN-4).
def f(a=1):
    return a


def h(*, b=1):
    return b


names = dir()
d = f.__defaults__
h.__kwdefaults__["b"] = 20
del f.__defaults__
setattr(f, "__defaults__", (2,))
f.__code__ = h.__code__
stars = dir(*[f])
