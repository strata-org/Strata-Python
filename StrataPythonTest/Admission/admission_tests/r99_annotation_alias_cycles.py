# Aliases that read themselves, in a function body and in a signature, aliases that read the
# alias below them twice, with a problem at the bottom (each read gives one line), and aliases
# whose strings name something that the module binds only under an if, binds twice, or nothing,
# or aren't dotted names.
from typing import Optional, TypeAlias, Union

if len("a") == 1:
    Cond = int


class K:
    pass


A = Union[A, A]
B = Union[C, C]
C = Union[B, B]
X = Optional["Cond"]
Y = Optional["Missing"]
Z: TypeAlias = "Cond"
Twice = int
Twice = str
V = Optional["Twice"]
W = Optional["list[int]"]
D0 = K[int]
D1 = Union[D0, D0]
D2 = Union[D1, D1]
D3 = Union[D2, D2]
D4 = Union[D3, D3]
D5 = Union[D4, D4]
D6 = Union[D5, D5]
D7 = Union[D6, D6]
D8 = Union[D7, D7]
D9 = Union[D8, D8]
D10 = Union[D9, D9]
D11 = Union[D10, D10]
D12 = Union[D11, D11]


def f(a: A, b: B, d: D12) -> None:
    x: A = 0
    y: B = 0
    z: D12 = 0
    s: X = None
    t: Y = None
    u: Z = 0
    v: V = None
    w: W = None
    print(a, b, d, x, y, z, s, t, u, v, w)
