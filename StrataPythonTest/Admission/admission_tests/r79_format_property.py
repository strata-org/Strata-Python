# A known false rejection: reading a property named format is rejected as a format string that
# isn't a literal (REFL-1), because the rule can't tell whether a .format receiver is a str.
class C:
    def __init__(self) -> None:
        self.v = 0

    @property
    def format(self) -> int:
        return self.v

    @format.setter
    def format(self, n: int) -> None:
        self.v = n


c = C()
c.format = 3
print(c.format)
