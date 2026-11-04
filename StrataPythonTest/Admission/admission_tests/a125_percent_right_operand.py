# A % whose left operand isn't a str literal is admitted when its right operand is a tuple
# display, a number or a str literal, also as %=.
def f(x: int, s: str, t: str) -> None:
    print(x % 2, x % 2.5, x % -1, s % (1, 2), t % "a")
    x %= 3
    print(x)


f(7, "%s-%s", "<%s>")
