# PyLate v0 finds a field that only a method writes, not __init__.
class Counter:
    def __init__(self) -> None:
        pass

    def start(self) -> None:
        self.count = 0


c = Counter()
c.start()
