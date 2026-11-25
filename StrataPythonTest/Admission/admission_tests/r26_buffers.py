# Buffers and serialization are memory outside the object model: rejected by design.
import array
import shelve
import copyreg

b = bytearray(3)


class B:
    def __buffer__(self, flags: int) -> memoryview:
        return memoryview(b"")
