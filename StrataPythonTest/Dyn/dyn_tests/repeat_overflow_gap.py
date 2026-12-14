# Test: a str repetition of exactly 2**63 - 1 characters, too long to model but not too long for CPython's length check, where CPython raises MemoryError, stops with a gap
s = "abcdefg" * ((2 ** 63 - 1) // 7)
