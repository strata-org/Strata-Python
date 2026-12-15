from dataclasses import dataclass

class Proxy:
    def __getattribute__(self,name):
        if name == '__class__': seen.append(0)
        return getattr(int,name)
seen=[]
class Result(str):
    def __format__(self, spec): return 'raw' if seen else 'WRONG'
class X:
    def __repr__(self): return Result('raw')
from dataclasses import field
@dataclass
class D:
    x: Proxy() = field(init=False)
    y: object = X()
print(D.__doc__)
