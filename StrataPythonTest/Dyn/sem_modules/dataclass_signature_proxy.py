from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        assert spec == ''
        print('format called')
        return 'formatted'

class Proxy:
    def __getattribute__(self, name):
        return getattr(int, name)

    def __repr__(self):
        return S('int')

@dataclass
class D:
    x: Proxy()

print(D.__doc__)
