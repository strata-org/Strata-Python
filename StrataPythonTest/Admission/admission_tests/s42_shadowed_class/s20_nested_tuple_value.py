# A comprehension's variable K inside a nested tuple of classes.
class K:
    pass


class J:
    pass


def f() -> None:
    x = J()
    d = {"a": 1, "b": 2}
    for k in d:
        ys = [isinstance(x, ((K,),)) and d.pop("b") for K in [J]]
    print(d)


f()
