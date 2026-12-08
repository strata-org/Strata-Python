# A function's defaults live on its function object: each is evaluated once, at the def, and
# every call that omits the argument binds that same object.
def make_list():
    return []

def f(a, x=make_list(), *, k=1):
    return x

print(f(0) is f(0))
print(f.__defaults__[0] is f(0))
print(f.__kwdefaults__)
f(0).append(1)
print(f(0), f.__defaults__)
