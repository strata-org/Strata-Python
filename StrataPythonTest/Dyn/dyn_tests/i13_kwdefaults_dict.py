# Each call reads the dict that f.__kwdefaults__ gives: a dict method that changes it changes
# the next call's defaults, and a bound method reads its function's dict.
def f(*, j=0, k=1):
    return (j, k)

f.__kwdefaults__.update(k=5)
print(f())
f.__kwdefaults__.clear()
try:
    f()
except TypeError as e:
    print(e)

class C:
    def m(self, *, k=1):
        return k

C().m.__kwdefaults__["k"] = 3
print(C().m())

# An entry for a keyword-only parameter without a default gives it one, an entry named like a
# positional parameter is not read, and a deleted entry takes the default away.
def g(a, *, j, k=1):
    return (a, j, k)

g.__kwdefaults__["j"] = 3
print(g(0))
g.__kwdefaults__["a"] = 5
try:
    g()
except TypeError as e:
    print(e)
del g.__kwdefaults__["k"]
try:
    g(0)
except TypeError as e:
    print(e)
d = g.__kwdefaults__
d["k"] = 9
print(g(0), g.__kwdefaults__ is d)

# An entry of g.__dict__ named __kwdefaults__ doesn't change g's defaults: CPython 3.12 still
# prints the dict d and (0, 3, 9). The semantics stops with a gap at g.__dict__.
g.__dict__["__kwdefaults__"] = {"k": 7}
print(g.__kwdefaults__, g(0))
