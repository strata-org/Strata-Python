from dataclasses import dataclass

try:
    @dataclass
    class A:
        __annotations__ = list[int]
except ValueError:
    print('ValueError')

try:
    @dataclass
    class B:
        __annotations__ = int | str
except ValueError:
    print('ValueError')
