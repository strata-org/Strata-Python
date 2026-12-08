# A generator function's defaults are evaluated at its def, as any function's, and
# g.__defaults__ reads them. The translator rejects the generator function itself.
def g(x=[]):
    yield x

print(g.__defaults__)
