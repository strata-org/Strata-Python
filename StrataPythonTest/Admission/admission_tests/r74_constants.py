# No bytes or complex constant, and ... only in an annotation or as a stub's or class's body
# (VALS-1).
b = b"x"
c = 1j
e = ...


def not_a_stub() -> int:
    ...
    return 1


class Partial:
    ...
    x: int
