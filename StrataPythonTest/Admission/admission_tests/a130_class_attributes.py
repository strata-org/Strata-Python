# A read K.n of a program class K that names a binding of a class of K's MRO is admitted: a method,
# one that a program base binds, and one that a builtin base has and the list holds.
class K:
    def get(self) -> int:
        return 1


class L(K):
    pass


class M(list):
    pass


print(K.get, L.get(L()), M.append)
