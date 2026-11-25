# classmethod and staticmethod other than as the only decorator of a method, and a decorator
# that reads a method of the class body.
@staticmethod
def f() -> int:
    return 1


g = staticmethod(f)


class C:
    @staticmethod
    @classmethod
    def h(cls) -> int:
        return 1


class D:
    def staticmethod(self) -> int:
        return 1

    @staticmethod
    def k() -> int:
        return 2
