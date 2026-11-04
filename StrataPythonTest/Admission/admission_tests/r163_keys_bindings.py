# CPython calls a program object's keys for f(**o), dict(o) and d.update(o), which the rules don't
# model, so every binding of the attribute keys on a program object is rejected: a method, a
# __slots__ entry, also when __slots__ is a single string, a write and a literal setattr. A write by
# a computed name is the analysis-based computed-attribute-name.
class M:
    def keys(self):
        return ["a"]

    def __getitem__(self, k):
        return 1


class S:
    __slots__ = "keys"


class N:
    def __init__(self):
        self.keys = 1


o = N()
setattr(o, "keys", 2)


def f(**kw):
    return kw


print(f(**M()))
