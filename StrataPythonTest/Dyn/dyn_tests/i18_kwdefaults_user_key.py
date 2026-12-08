# A stored key whose hash is the name's and whose __eq__ raises. CPython 3.12 runs that __eq__ only
# when it reads __kwdefaults__ for k: f(0, k=2), f() and f(1, 2) don't run it, and f(0) raises.
# The semantics gives the first three and stops with a gap at f(0).
class S(str):
    def __eq__(self, other):
        print("eq ran")
        raise ValueError("eq")
    __hash__ = str.__hash__

def f(a, *, k=1):
    return (a, k)

f.__kwdefaults__.clear()
f.__kwdefaults__[S("k")] = 9
print(f(0, k=2))
try:
    f()
except TypeError as e:
    print(e)
try:
    f(1, 2)
except TypeError as e:
    print(e)
try:
    print(f(0))
except ValueError as e:
    print("raised", e)
