# A method's body doesn't see its class's names: K there is the module's class K, whatever C binds.
class K:
    pass


class C:
    def m(self) -> None:
        setattr(K, "x", 1)

    def K(self) -> int:
        return 7


C().m()
print(hasattr(K, "x"))
