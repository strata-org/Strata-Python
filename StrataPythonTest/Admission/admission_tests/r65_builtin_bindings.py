# A binding of a builtin's name (REFL-3): at module level, as a parameter, a lambda's parameter,
# a comprehension's target, and in a class body whose own annotations read it.
def len(x) -> int:
    return 0


def f(id: int, type: str) -> int:
    return id


g = lambda list: list
xs = [str for str in ["a"]]


class K:
    int = str
    x: int
