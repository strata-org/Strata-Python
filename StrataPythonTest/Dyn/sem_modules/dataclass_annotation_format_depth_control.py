# The annotation's formatter runs outside formatannotation's frame. One extra frame would
# stop this recursion before the signature is printed.
from dataclasses import dataclass

def rec(n):
    if n:
        return rec(n - 1)
    return 0

class S(str):
    def __format__(self, spec):
        rec(892)
        return 'formatted'

class X:
    def __repr__(self):
        return S('raw')

@dataclass
class D:
    x: X()

print(D.__doc__)
