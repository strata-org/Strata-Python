from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        assert spec == ''
        print('format', self)
        return self

class X:
    def __init__(self, name):
        self.name = name

    def __repr__(self):
        print('repr', self.name)
        return S(self.name)

@dataclass
class D:
    a: X('annotation a') = X('default a')
    b: X('annotation b') = X('default b')

print(D.__doc__)
print(repr(D(X('value a'), X('value b'))))
