# As setattr_default.py, with the method named other.
class K:
    pass


class C:
    def m(self, d=setattr(K, "x", 1)) -> None:
        pass

    def other(self) -> int:
        return 7


print(hasattr(K, "x"))
