# super() in a static method, and in a method without parameters: it needs the method's first
# argument.
class A:
    def f(self) -> int:
        return 1


class B(A):
    @staticmethod
    def s() -> int:
        return super().f()

    @staticmethod
    def t(x: int) -> int:
        return super().f()

    def u() -> int:
        return super().f()
