# Defaults beside captures: a method with defaults that calls super() and reads __class__, a nested
# def with defaults that captures two variables, keyword-only defaults among required keyword-only
# parameters, mutable positional-only and keyword-only defaults, and lambdas whose default is a
# comprehension's variable.
class A:
    def m(self, x=1):
        return x

class B(A):
    def m(self, x=2, *, y=3):
        return (super().m(x), y, __class__.__name__)

print(B().m(), B().m(5, y=6))

def outer():
    a = 10
    b = 20
    def g(p=a + 1, *, q=b):
        return (p, q, a, b)
    a = 11
    return g

g = outer()
print(g(), g.__defaults__, g.__kwdefaults__, len(g.__closure__))

def h(*, a, b=1, c):
    return (a, b, c)

print(h(a=0, c=2), h.__defaults__, h.__kwdefaults__)

def k(a, b=[], /, c={}, *args, d=(), **kw):
    b.append(1)
    return (a, b, c, args, d, kw)

print(k(0), k(0), k.__defaults__, k.__kwdefaults__)
fs = [lambda y=x: y for x in range(3)]
print([f() for f in fs])
