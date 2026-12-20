# A float compared with an instance of a subclass of int. When the int has more than 48 bits and
# its class defines __neg__ or a comparison, CPython's float comparison may call them, which the
# model doesn't do yet: it stops with a gap. The other cases call nothing and agree.
class I(int):
    def __eq__(self, o):
        print("I.__eq__")
        return int.__eq__(self, o)
    __hash__ = int.__hash__
class P(int):
    pass
print(2.5 == I(2))
print(2.0**47 == I(2**47))
print(0.0 == I(2**60), -1.0 < I(2**60))
print(float("inf") > I(2**60), float("nan") == I(2**60))
print(2.0**53 == P(2**53), 2.0**53 < P(2**53 + 1))
print(2.0**53 == I(2**53 + 1))
