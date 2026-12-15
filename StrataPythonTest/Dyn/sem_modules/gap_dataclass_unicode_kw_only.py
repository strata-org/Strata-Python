import dataclasses as dc

try:
    class Default:
        def __get__(self, obj, cls):
            print('default read')
            raise ValueError('default')

    @dc.dataclass
    class D:
        marker: 'dc\xa0.KW_ONLY' = Default()
        x: int = 2
    print(D.__doc__)
except (AttributeError, TypeError, ValueError) as e:
    print(type(e).__name__)
