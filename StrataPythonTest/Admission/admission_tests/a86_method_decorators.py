# A class method and a static method, each the only decorator of its method.
class C:
    def __init__(self) -> None:
        self.v = 1

    @classmethod
    def make(cls) -> "C":
        return cls()

    @staticmethod
    def add(x: int, y: int) -> int:
        return x + y


print(C.make().v + C.add(1, 2))
