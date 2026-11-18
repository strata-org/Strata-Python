# PyLate v0 finds a store to a field outside the class's layout. The reader admits the store,
# because another class has a field of that name.
class P:
    def __init__(self) -> None:
        self.x = 0


class Q:
    def __init__(self) -> None:
        self.y = 0


def tag(p: P) -> None:
    p.y = 1


tag(P())
