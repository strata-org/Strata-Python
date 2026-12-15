import dataclasses as dc
class Default:
    def __get__(self, obj, cls):
        print('default read')
        raise ValueError('must not fetch a KW_ONLY default')
class Name(str): pass
try:
    @dc.dataclass
    class D:
        marker: 'dc.KW_ONLY' = Default()
        x: Name('int')
    print(D.__doc__)
except ValueError as e:
    print(str(e))
