# Chains of aliases: each alias is checked once, however many times other aliases read it.
from typing import Optional, Union
A0 = int
A1 = Optional[A0]
A2 = Optional[A1]
A3 = Optional[A2]
A4 = Optional[A3]
A5 = Optional[A4]
A6 = Optional[A5]
A7 = Optional[A6]
A8 = Optional[A7]
B0 = int
B1 = Union[B0, B0]
B2 = Union[B1, B1]
B3 = Union[B2, B2]
B4 = Union[B3, B3]
B5 = Union[B4, B4]
B6 = Union[B5, B5]
B7 = Union[B6, B6]
B8 = Union[B7, B7]
B9 = Union[B8, B8]
B10 = Union[B9, B9]
B11 = Union[B10, B10]
B12 = Union[B11, B11]
B13 = Union[B12, B12]
B14 = Union[B13, B13]
B15 = Union[B14, B14]
B16 = Union[B15, B15]
B17 = Union[B16, B16]
B18 = Union[B17, B17]
B19 = Union[B18, B18]
B20 = Union[B19, B19]


def f(y: A8) -> None:
    x: A8 = 0
    z: B20 = 0
    print(x, y, z)


f(0)
