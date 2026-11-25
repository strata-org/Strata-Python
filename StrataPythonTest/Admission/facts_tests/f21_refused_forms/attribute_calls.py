# getattr, hasattr and setattr with literal names.
class C:
    def __init__(self) -> None:
        self.x = 1


c = C()
setattr(c, "x", 2)
n = getattr(c, "x") + hasattr(c, "x")
