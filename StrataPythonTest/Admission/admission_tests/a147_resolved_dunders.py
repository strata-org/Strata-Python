# A dunder read is admitted on super() in a method and on a program class: super().__init__() and
# K.__init__(self).
class K:
    def __init__(self) -> None:
        self.n = 1

    def __len__(self) -> int:
        return self.n


class L(K):
    def __init__(self) -> None:
        super().__init__()
        K.__init__(self)


print(len(L()), len(K()))
