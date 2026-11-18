# __init__ sets x on one path only, and a method writes it later: first-write is unchecked.
class A:
    def __init__(self, f: bool) -> None:
        if f:
            self.x = 0

    def later(self) -> None:
        self.x = 1


a = A(False)
a.later()
