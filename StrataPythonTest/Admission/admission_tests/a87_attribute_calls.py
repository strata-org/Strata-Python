# getattr, hasattr and setattr with literal names, which the rules read as the attribute accesses
# that they make, and with names that the program computes, which a later stage must check.
class C:
    def __init__(self) -> None:
        self.x = 1


def pick(n: int) -> str:
    return "x" if n > 0 else "y"


c = C()
print(getattr(c, "x"), hasattr(c, "y"), getattr(c, "y", 0))
setattr(c, "x", 2)
name = pick(1)
print(getattr(c, name))
setattr(c, name, 3)
print(getattr(c, "x", **{}), getattr(c, *["x"]))
