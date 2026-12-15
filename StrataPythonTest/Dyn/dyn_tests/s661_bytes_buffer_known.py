# bytes + bytes, where one operand is an instance of a subclass of bytes with __buffer__: CPython
# reads that operand through its __buffer__, but the model reads its bytes directly: a known bug.
class R(bytes):
    def __buffer__(self, flags):
        print("R.__buffer__")
        return memoryview(b"ZZ")
print(b"a" + R(b"b"))
print(R(b"b") + b"a")
