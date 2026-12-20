# bytes.__add__ called on an instance of a bytes subclass whose __buffer__ returns other bytes:
# CPython concatenates what __buffer__ gives, which the model doesn't do yet: it stops with a gap.
class R(bytes):
    def __buffer__(self, flags):
        print("R.__buffer__")
        return memoryview(b"ZZ")
print(bytes.__add__(b"a", R(b"b")))
