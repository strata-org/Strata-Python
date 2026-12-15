from dataclasses import dataclass

class S(str):
    def __format__(self, spec):
        assert spec == ''
        print('format called')
        return 'formatted'

seen = False
class A:
    def __getattribute__(self,name):
        global seen
        if name == '__class__': seen = True
        if name == '__module__':
            A.__getattribute__ = object.__getattribute__
            if seen: return 'typing'
        return object.__getattribute__(self,name)
    def __repr__(self): return S('int')

@dataclass
class D:
    x: A()
print(D.__doc__)
