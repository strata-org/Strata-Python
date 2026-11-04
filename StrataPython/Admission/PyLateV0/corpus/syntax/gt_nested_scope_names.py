"""Names the whole-module checks must not mistake for others.

- A comprehension variable named like a module variable is the
  comprehension's own.
- An annotation may name a builtin the analysis doesn't model (`bytes`): it
  reads an unknown annotation as any value.
- A call before a later `def` is fine when nothing reads that `def`.
"""
x = 3
squares = [x * x for x in range(x)]


def doubled(n: int) -> list:
    return [x + x for x in range(n)]


def as_bytes(s: str) -> bytes:
    return s.encode()


total = len(squares)


def unused() -> int:
    return 0
