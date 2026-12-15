from dataclasses import dataclass

class S(str):
    def __str__(self):
        print('str called')
        return 'strd'

class X:
    def __repr__(self):
        return S('raw')

@dataclass
class D:
    x: X() = X()

print(D.__doc__)
print(repr(D()))
