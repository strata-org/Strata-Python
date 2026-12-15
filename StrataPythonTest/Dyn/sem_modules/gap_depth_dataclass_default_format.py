# With 100 Python frames below the module, CPython first raises at make(127). Only the
# formatter recurses; repr returns a string subclass without recursing.
from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        if self.depth > 0:
            make(self.depth - 1)
        return 'formatted'

class X:
    def __init__(self, depth):
        self.depth = depth

    def __repr__(self):
        s = S('raw')
        s.depth = self.depth
        return s

def make(n):
    @dataclass
    class D:
        x: object = X(n)
    return D

try:
    make(127)
    print('ok')
except RecursionError:
    print('RecursionError')
