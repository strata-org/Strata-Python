# bytes + bytes, where one operand is an instance of a subclass of bytes with __buffer__: CPython
# reads that operand through its __buffer__, which the model doesn't do yet: it stops with a gap.
class R(bytes):
    def __buffer__(self, flags):
        print("R.__buffer__")
        return memoryview(b"ZZ")
print(b"a" + R(b"b"))
