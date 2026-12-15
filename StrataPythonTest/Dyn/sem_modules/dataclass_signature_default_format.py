from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        assert spec == ''
        print('format called')
        return 'formatted'

class X:
    def __repr__(self):
        return S('raw')

@dataclass
class D:
    x: object = X()
print(D.__doc__)
