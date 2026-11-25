# A class pattern's keyword reads an attribute, as o.name does, so the attribute rules apply.
x = 1


def f():
    return x


match f:
    case object(__globals__=g):
        g["x"] = 42

match print:
    case object(__self__=b):
        pass


def g():
    yield 1


match g():
    case object(gi_frame=fr):
        pass


class K:
    def __init__(self):
        self.a = 1


match K():
    case object(__dict__=d):
        pass
