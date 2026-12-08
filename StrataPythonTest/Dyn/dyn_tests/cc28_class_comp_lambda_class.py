# Scopes nested in class-body comprehensions that read the class's __class__ cell, directly, through
# super(), or through a nested comprehension or lambda: CPython gives them the class's cell, which
# the translation doesn't, so the scope pass rejects them.
class B:
    def who(self):
        return "B"

class C(B):
    def m(self):
        return __class__
    fs = [lambda: __class__ for _ in (1,)]
    gs = [lambda self: super().who() for _ in (1,)]
    hs = [lambda: [__class__ for _ in (1,)] for _ in (1,)]
    ks = [lambda: lambda: __class__ for _ in (1,)]

print(C.fs[0]() is C, C.gs[0](C()), C.hs[0]()[0] is C, C.ks[0]()() is C)
