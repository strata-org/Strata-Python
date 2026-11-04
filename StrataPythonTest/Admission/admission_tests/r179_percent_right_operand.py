# A % whose left operand isn't a str literal is admitted only if its right operand is a tuple
# display, a number or a str literal: CPython reads the right operand by its type, as the format's
# arguments, as a mapping, or as a number. Each % below is rejected (unmodelled-syntax).
def f(x: int, y: int, s: str, d: dict) -> None:
    print(x % y)
    print(s % d)
    x %= y
    print(f"{x}" % y)


f(7, 3, "%(a)s", {"a": 1})
