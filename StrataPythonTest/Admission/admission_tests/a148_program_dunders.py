# A dunder of a program class, or of an instance of one, is admitted when a program class of its
# MRO binds it before any builtin class: K.__len__(k), k.__len__() and L().__len__() for a
# subclass L of K.
class K:
    def __len__(self) -> int:
        return 2


class L(K):
    pass


k = K()
print(K.__len__(k), k.__len__(), L().__len__(), L.__len__(L()))
