# As method_setattr.py, with a plain attribute write.
class K:
    pass


class C:
    def m(self) -> None:
        K.x = 1

    def K(self) -> int:
        return 7


C().m()
print(hasattr(K, "x"))
