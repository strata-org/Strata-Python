# A read of an attribute that the list of builtins holds is admitted: "a".upper() and n.real on any
# value of the program that has the name, xs.copy() on a name bound once to a list display, where
# frozenset.copy, which the list doesn't hold, can't be read, and the exception method add_note
# with the argument that it takes.
def f(x: str, n: int) -> None:
    print(x.upper(), n.real, x.count("a"))


xs = [1]
print(xs.copy(), "a".upper(), [1].copy(), list(xs).copy())


def g() -> None:
    ys = {1: 2}
    print(ys.copy(), ys.get(1))


try:
    raise ValueError("v")
except ValueError as e:
    e.add_note("n")
    print(e.args)
e2 = ValueError("w")
e2.add_note("n")
f("a", 1)
g()
