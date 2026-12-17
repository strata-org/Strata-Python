# The annotations of function bodies, which CPython never evaluates, as declarations that carry
# them as text.  A local's is on its cell (ref-to-reg moves it onto each stored value), a captured
# local's on its cell object; an attribute's and an item's name their target as the store does; a
# global's names the module and the name.  A parenthesized name the function can't store into gets
# none, nor does one after a return or in a handler that no path reaches.  The text is
# ast.unparse's, private names mangled.
from typing import Callable, Literal, Optional
import typing

g = 0


class Player:
    name: str
    score: int

    def __init__(self, n):
        self.name: bool = n
        self.score: bool = n

    def reset(self):
        self.retries: int = 0


class Account:
    Money = int
    balance: Money

    def __init__(self):
        self.limit: Money = 0


class Secret:
    __T = int

    def __init__(self):
        self.__x: int = 0
        __n: __T = 1
        self.v: __T[self.__b] = 2


def locals_(c):
    n: int
    m: int = 0
    if c:
        m = "a"
        k: str = "b"
    else:
        k = 1
    return m, k


def before(c):
    n = "a"
    n: int = 0
    return n


def twice():
    n: int = 0
    n: str = "s"
    return n


def param(n):
    n: int
    return n


def deleted():
    n: int = 0
    del n


def outer():
    x: int = 0
    y = 1

    def inner():
        nonlocal x
        (x): int = 1
        (y): int
        return x, y

    return inner


# A method's `__class__` and `__classdict__`, declared nonlocal, are the class's own cell objects.
class Cells:
    def m(self):
        nonlocal __class__, __classdict__
        (__class__): int
        (__classdict__): dict


def globals_():
    global g
    (g): int = 5
    (h): int
    return g


def implicit_global():
    print(m)
    (m): int
    return 1


def targets(a, i, o):
    a[i]: int
    a[1:2]: int = [0]
    a[::2]: int
    a[1:2, 3]: int
    a[*i]: int = 0
    a[1, (*i,)]: int = 0
    o.p.q: str
    return a


def texts(c):
    a: dict[str, list[int]] = {}
    b: int | None = None
    d: "Money" = 0
    e: Callable[[int], str] = str
    f: typing.Optional[int] = None
    h: tuple[()] = ()
    j: Literal[1, "a"] = 1
    k: -1 = 0
    m: (y := int) = 0
    p: Literal['a"b\n'] = 'a"b\n'
    q: (A | B)[int] = 0
    r: 10**20 = 0
    t: f"{c!r:>{c}}" = 0
    u: 1.50 = 0
    v: 1e16 = 0
    w: "a" "b" = 0
    x: b"ab" = 0
    z: 1j = 0
    return a


def early(self):
    self.x = "s"
    return
    self.x: int = 0


def early_local():
    n = "a"
    return n
    n: int = 0


def dead_handler(a):
    n = a
    try:
        pass
    except ValueError:
        n: int
    return n


# The annotation texts of more expressions, quoted strings, f-strings and mangled names.
class _Texts:
    def literals(self, c, w):
        a0: f"{f'{c}'}" = 0
        a1: f"{c!r:>{w}}" = 0
        a2: f"{'a'}" = 0
        a3: f"{c:{'>'}10}" = 0
        a4: f'{"a"}' = 0
        a5: f"{{}}" = 0
        a6: f"a\nb" = 0
        a7: f"{c=}" = 0
        a8: f"{c:}" = 0
        a9: f"""{c}
""" = 0
        b0: f"a\\b{c}" = 0
        b1: f"it's {c} \"q\"" = 0
        b2: f"{c!s}{c!a}" = 0
        b3: f"{ {1: 2} }" = 0
        b4: f"{c:{w}.{w}}" = 0
        b5: f"{c:\n}" = 0
        b6: f"x'y\"z'''w" = 0
        b7: f"{c}'''\"\"\"" = 0
        b8: f"{'\n'}" = 0
        b9: f"{c:'}" = 0
        c0: 'a"b' = 0
        c1: "it's" = 0
        c2: 'both \' and "' = 0
        c3: "tab\there" = 0
        c4: "nul\x00" = 0
        c5: "\u2028" = 0
        c6: "😀é" = 0
        c7: "\xad\xa0\x85" = 0
        c8: "\\" = 0
        c9: u"u" = 0
        d0: b'\x00' = 0
        d1: b"it's" = 0
        d2: b'both \' "' = 0
        d3: b'\x80\xff' = 0
        d4: b'\\' = 0
        d5: b'\t\n\r' = 0
        d6: b"" = 0
        d7: "" = 0
        e0: 1e-5 = 0
        e1: 0.1 = 0
        e2: 1e309 = 0
        e3: 1_000.0 = 0
        e4: 2.0 = 0
        e5: 1e22 = 0
        e6: 123456789012345678.0 = 0
        e7: 1e16j = 0
        e8: 0j = 0
        e9: 1e309j = 0
        f0: 0x10 = 0
        f1: 10**100 = 0
        f2: True.real = 0
        f3: (1).real = 0
        f4: 1.0.real = 0
        f5: (-1).real = 0
        f6: ....__class__ = 0
        f7: None = 0
        f8: ... = 0
        f9: 1.5j.imag = 0

    def expressions(self, c, w):
        g0: tuple[*Ts] = 0
        g1: a[*b] = 0
        g2: f(*a, **k) = 0
        g4: f(**(a or b)) = 0
        h0: a < b < c = 0
        h1: not a and b or c = 0
        h2: a and b and (not c) = 0
        h3: not (a and b) = 0
        h4: (a or b) and c = 0
        h5: a if b else (c if d else e) = 0
        h6: (a if b else c) if d else e = 0
        i3: a[1:2:3] = 0
        i4: a[::] = 0
        i5: a[:, 1:] = 0
        i6: a[(y := 1):] = 0
        i7: a[x if c else y:] = 0
        i8: (y := a + b) = 0
        i9: a[b, c] = 0
        j0: a[(b, c)] = 0
        j1: a[(b,)] = 0
        j2: a[()] = 0
        j3: (1, 2) = 0
        j4: () = 0
        j5: (1,) = 0
        j6: -(1) = 0
        j7: -(-1) = 0
        j8: ~a ** b = 0
        j9: (-a) ** b = 0
        k0: a ** -b = 0
        k1: a - (b - c) = 0
        k2: (a - b) - c = 0
        k3: a | b & c ^ d = 0
        k4: (a | b) & c = 0
        k5: a << b >> c = 0
        k6: a @ b // c % d = 0
        k7: a is not b = 0
        k8: a not in b = 0
        k9: (a < b) < c = 0
        l0: a < (b < c) = 0
        l1: {**d, 'a': 1, **(e or f)} = 0
        l2: {} = 0
        l3: [] = 0
        l4: [*a, *b] = 0
        l5: {*a} = 0
        l6: (*a, b) = 0
        l7: f(a)(b)[c].d = 0
        l8: a.b.c = 0
        l9: f(a=1, *b, c=2, **d) = 0
        m0: (a := 1) or b = 0
        m1: a if (b := c) else d = 0
        m2: not not a = 0
        m3: -+~a = 0
        m4: (not a) == b = 0
        m5: a == (not b) = 0
        m8: Literal['a"b\n'] = 0
        m9: Literal["it's"] = 0


def fstrings(c, w):
    a0: '\'\'\'"""' = 0
    a1: "'\"\n" = 0
    a2: f"'\"" = 0
    a3: f"'\"{c}'''\"\"\"" = 0
    a4: f"{c!r:'\"}" = 0
    a5: f"{c=:>10}" = 0
    a6: f"{f"{f"{f"{c}"}"}"}" = 0
    a7: f"{'\'\"'}" = 0
    a8: f"{c}\r\x7f\x00" = 0
    a9: f"{'''a'''}{"""b"""}" = 0
    b0: f"{c:{w}{'x'}}" = 0
    b1: f"a{{b}}c{c}" = 0
    b2: f"{c!r}" f"{w}" "lit" = 0
    b3: b'\'"' = 0
    b4: b"\"" = 0
    b5: f"{c:{f'{w}'}}" = 0
    b7: f"{c:%Y-%m-%d}" = 0
    b8: f"\N{BULLET} {c}" = 0
    b9: f"{c}\\" = 0
    c0: f"{c}'" = 0
    c1: f"{c}\"" = 0
    c2: f"'''{c}" = 0
    c3: f"࢐{c}" = 0
    c4: "࢐" = 0
    c7: f"{c if c else w}" = 0
    c8: f"{(c, w)}" = 0
    c9: f"{c, w}" = 0
    d0: f"{*c,}" = 0
    d1: "it's\ud800" = 0
    d2: f"a\udc80{c}" = 0
    d3: f"'\"{c}'''\"\"\"\udfff" = 0
    d4: f"'''\"{c}\"\"\"\ud800" = 0


class _Priv:
    __A = 1
    def m(self):
        n0: __T = 0
        n1: __T[a.__b] = 0
        n2: __x__ = 0
        n5: f(__kw=1) = 0
        n6: __a.__b.__c__ = 0
        def inner():
            n7: __U = 0
            class __Nested:
                def mm(self):
                    n8: __V = 0
            n9: __W = 0
        self.__z: __Q = 0

class ___:
    def m(self):
        o0: __T = 0

class _A:
    class B__:
        def m(self):
            o1: __T = 0
    def m(self):
        o2: __T = 0

def top():
    o3: __T = 0
    class C:
        o4: __T
        def m(self):
            o5: __T = 0
