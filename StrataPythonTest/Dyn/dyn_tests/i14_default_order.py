# CPython 3.12 evaluates a def's decorators, then its positional defaults, then its keyword-only
# defaults, then its annotations, and applies the decorators last. A method's keyword-only
# default is keyed by its mangled name, and a lambda keeps its defaults as a def does.
def trace(x):
    print("ran", x)
    return x

def make_deco():
    print("decorator")
    def deco(fn):
        print("applied")
        return fn
    return deco

@make_deco()
def f(a: trace("ann a") = trace("a"), /, b=trace("b"), *, c: trace("ann c") = trace("c")) -> trace("ret"):
    return (a, b, c)

print(f(), f.__defaults__, f.__kwdefaults__)

class C:
    def m(self, *, __k=1):
        return __k

print(C.m.__kwdefaults__, C().m(_C__k=2))

g = lambda x=4, *, y=5: (x, y)
print(g(), g.__defaults__, g.__kwdefaults__)
