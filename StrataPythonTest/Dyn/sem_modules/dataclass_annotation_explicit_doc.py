from dataclasses import dataclass
seen = False
class S(str):
    def __format__(self,spec): return 'raw' if seen else 'WRONG'
class Proxy:
    def __getattribute__(self,name):
        global seen
        if name == '__class__': seen=True
        return getattr(int,name)
    def __repr__(self): return S('raw')
p=Proxy()
@dataclass
class D:
    "My documentation."
    x: p
print(repr(D(p)))
