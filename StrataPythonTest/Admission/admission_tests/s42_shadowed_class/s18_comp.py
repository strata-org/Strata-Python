# A binding of a module class's name in a function, e.g. K = J or a loop or comprehension
# variable K: isinstance(x, K) must not be narrowed by the class K.
class K:
    pass


class J:
    pass


def f() -> None:
    x = J()
    d = {"a": 1, "b": 2}
    for k in d:
        ys = [1 for K in [J] if isinstance(x, K) and d.pop("b")]
    print(d)


f()
