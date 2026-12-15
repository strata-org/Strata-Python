from dataclasses import dataclass
class P:
    def __getattribute__(self, name):
        if name == '__class__':
            return dict
        return object.__getattribute__(self, name)
    def keys(self):
        return ['x']
    def __getitem__(self, k):
        return int
try:
    @dataclass
    class D:
        __annotations__ = P()
    print(D.__doc__)
except ValueError as e:
    print('ValueError')
