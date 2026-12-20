# bytes + bytes, where an operand's class defines __release_buffer__: CPython calls it after it has
# read the operand through the buffer protocol, which the model doesn't do yet: it stops with a gap.
class R(bytes):
    def __release_buffer__(self, view):
        print("R.__release_buffer__")
print(b"a" + R(b"b"))
