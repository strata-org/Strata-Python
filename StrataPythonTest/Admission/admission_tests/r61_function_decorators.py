# Function decorators other than @property, its setter, @classmethod and @staticmethod in a
# class body (CGEN-5): a user decorator, a property's getter and deleter, a setter of another
# name, and @property outside a class body.
def deco(f):
    return f


@deco
def f() -> int:
    return 1


@property
def g(x):
    return x


class P:
    def __init__(self) -> None:
        self.v = 1

    @property
    def size(self) -> int:
        return self.v

    @size.getter
    def size(self) -> int:
        return self.v

    @size.deleter
    def size(self) -> None:
        pass

    @size.setter
    def other(self, n: int) -> None:
        self.v = n
