class A:
    def __init__(self, x: int | str) -> None:
        self.x = x


def f(d):
    a = d["a"]
    b = d["b"]
    a.x = 1
    return b.x


a0 = A("s")
r1 = f({"a": a0, "b": a0})
r2 = f({"a": A("s"), "b": A("s")})
