# As setattr_default.py, read back with getattr and a default.
class K:
    pass


class C:
    def m(self, d=setattr(K, "x", 1)) -> None:
        pass

    def K(self) -> int:
        return 7


print(getattr(K, "x", 0))
