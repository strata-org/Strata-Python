# Annotations that name a PySpec model class, directly and in a string.
import mylib


def f(k: "mylib.K") -> None:
    x: mylib.K = k
    y: "mylib.K" = k
    print(x, y)
