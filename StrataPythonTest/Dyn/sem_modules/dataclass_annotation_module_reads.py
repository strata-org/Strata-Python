from dataclasses import dataclass
mods = ['x', 'builtins', 'zzz']
class M(type):
    @property
    def __module__(cls):
        return mods.pop(0) if mods else 'end'
class A(metaclass=M):
    pass
@dataclass
class D:
    x: A
print(D.__doc__)
