# int.__pow__ and int.__rpow__ with a modulus: the base is reduced modulo the modulus, the result
# takes the sign of the modulus, a negative exponent takes the inverse of the base, a zero modulus
# or a missing inverse is a ValueError, and an operand or a modulus that isn't an int gives
# NotImplemented. The last line, float.__pow__ with a modulus, stops with a gap.
class I(int):
    pass


class J(int):
    def __index__(self):
        return 99


class F(float):
    pass


class K:
    def __index__(self):
        print("K.__index__")
        return 3


class P(int):
    def __pow__(self, o, m=None):
        print("P.__pow__")
        return super().__pow__(o, m)


class W(int):
    __pow__ = int.__rpow__


def show(f):
    try:
        r = f()
        print(type(r).__name__, r)
    except Exception as e:
        print(type(e).__name__, e)


show(lambda: (2).__pow__(3, 5))
show(lambda: (-2).__pow__(3, 5))
show(lambda: (-7).__pow__(3, 10))
show(lambda: (2).__pow__(3, -5))
show(lambda: (-2).__pow__(3, -5))
show(lambda: (2).__pow__(3, 0))
show(lambda: (2).__pow__(-1, 0))
show(lambda: (5).__pow__(3, 1))
show(lambda: (5).__pow__(3, -1))
show(lambda: (0).__pow__(0, 1))
show(lambda: (0).__pow__(-1, 1))
show(lambda: (2).__pow__(-1, -1))
show(lambda: (0).__pow__(0, 5))
show(lambda: (2).__pow__(0, 5))
show(lambda: (3).__pow__(-1, 7))
show(lambda: (3).__pow__(-2, 7))
show(lambda: (-3).__pow__(-1, 7))
show(lambda: (3).__pow__(-1, -7))
show(lambda: (7).__pow__(-3, -10))
show(lambda: (2).__pow__(-1, 4))
show(lambda: (0).__pow__(-1, 5))
show(lambda: (6).__pow__(-1, 4))
show(lambda: True.__pow__(2, 3))
show(lambda: (2).__pow__(3, True))
show(lambda: True.__pow__(True, True))
show(lambda: (3).__pow__(10**100, 7))
show(lambda: (3).__pow__(-10**100, 7))
show(lambda: (12345678901234567890).__pow__(98765432109876543210, 10**20 + 39))
show(lambda: (2).__rpow__(3, 5))
show(lambda: int.__rpow__(2, 3, 5))
show(lambda: int.__pow__(2, 3, 5))
show(lambda: (2).__pow__(I(3), 5))
show(lambda: (2).__pow__(3, I(5)))
show(lambda: I(2).__pow__(3, 5))
show(lambda: (2).__pow__(3.0, 5))
show(lambda: (2).__pow__(3, 5.0))
show(lambda: (2).__pow__(3, 'a'))
show(lambda: (2).__pow__('a', 5))
show(lambda: (2).__rpow__(3.0, 5))
show(lambda: (2).__pow__(F(3.0), 5))
show(lambda: (2).__pow__(3, 5, 6))
show(lambda: (2).__pow__(3, mod=5))
show(lambda: (2).__pow__(3, None))
show(lambda: (2).__pow__(3.0, 0))
show(lambda: (2).__pow__('a', 0))
show(lambda: (2).__pow__(3, 0.0))
show(lambda: (2).__pow__(3, False))
show(lambda: (2).__pow__(3, I(0)))
show(lambda: False.__pow__(-1, 3))
show(lambda: (4).__pow__(2, -4))
show(lambda: True.__rpow__(2, 3))
show(lambda: (2).__pow__(J(3), J(5)))
show(lambda: (2).__pow__(K(), 5))
show(lambda: (2).__pow__(3, K()))
show(lambda: (-1).__rpow__(3, 7))
show(lambda: P(2).__pow__(3, 5))
show(lambda: P(2).__pow__(3))
show(lambda: int.__pow__(2.0, 3, 5))
show(lambda: bool.__pow__(2, 3, 5))
show(lambda: W(2).__pow__(3, 5))
show(lambda: (2.0).__pow__(3, 5))
