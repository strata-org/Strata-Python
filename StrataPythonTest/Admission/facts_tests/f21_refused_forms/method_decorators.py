# A class method and a static method.
class C:
    @classmethod
    def make(cls) -> int:
        return 1

    @staticmethod
    def add(x: int) -> int:
        return x + 1


n = C.make() + C.add(1)
