# Annotations that name members of a PySpec model module other than its classes: a member that
# the model doesn't define, a model function, directly, through an import and through an alias,
# and a model type alias, which the rules don't read as a type yet, in code and in strings.
import mylib
from mylib import func as F

G = F


def f() -> None:
    a: "mylib.Missing" = 0
    b: mylib.func = 0
    c: "mylib.func" = 0
    d: F = 0
    e: G = 0
    i: mylib.Ints = []
    j: "mylib.Ints" = []
    print(a, b, c, d, e, i, j)
