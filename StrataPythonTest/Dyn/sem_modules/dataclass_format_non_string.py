from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        print('format called')
        return 4

class X:
    def __repr__(self):
        return S('raw')

@dataclass
class D:
    x: X()

@dataclass
class E:
    x: int = X()

print(D.__doc__)
print(E.__doc__)
try:
    print(repr(E()))
except TypeError as e:
    print(type(e).__name__, str(e))
