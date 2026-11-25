# K.m(x) in a staticmethod passes K.m any value as its first parameter, here a frozenset, so
# self.copy(), which may read frozenset.copy, is rejected (unmodelled-member).
class K:
    def m(self) -> object:
        return self.copy()

    @staticmethod
    def s(x: object) -> object:
        return K.m(x)


print(K.s(frozenset([1])))
