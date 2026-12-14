# Test: a bytes repetition of exactly 2**63 - 1 bytes, too long to model but not too long for CPython's length check, where CPython raises MemoryError, stops with a gap
b = b"abcdefg" * ((2 ** 63 - 1) // 7)
