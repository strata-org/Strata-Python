# Parameter defaults that aren't values of their annotations read as specs, through an alias of a
# builtin class and an alias of a program class, which PyLate v0 reads as any value.
class C:
    pass


IntAlias = int
KA = C


def f(x: IntAlias = "a", k: KA = 5) -> int:
    return 0
