# A policy abort is an obligation under which facts stand: a later stage checks that f(v) gets
# a bool. No class can subclass bool, so the analysis of f assumes nothing about what outside code
# passes it.
def f(x: bool) -> int:
    return x + 1


b = len([1]) > 0
v = True if b else "s"
r = f(v)
