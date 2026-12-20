# bytes + 1, where the left operand's class defines __buffer__: CPython reads the left operand
# through __buffer__ before it fails on the right one, which the model doesn't do yet: it stops
# with a gap.
class R(bytes):
    def __buffer__(self, flags):
        print("R.__buffer__")
        return memoryview(b"ZZ")
try:
    R(b"b") + 1
except TypeError as e:
    print("TypeError", e)
