# setattr and delattr write attributes: a literal name goes through the dunder rules, a computed
# one is rejected by design; and a class body may not import a module, which would be an
# attribute of the class.
class C:
    import typing as t


def fin(self):
    pass


name = "x"
setattr(C, "__del__", fin)
delattr(C, "__instancecheck__")
setattr(C, name, 1)
T = type(*("T", (), {}))


class K2:
    from dataclasses import dataclass as d


@K2.d(unsafe_hash=True)
class P:
    x: int


a = P(1)
a.__class__ = C
setattr(a, "__bases__", (C,))
