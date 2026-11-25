# super() only as super().name(...) directly in a method's body (SHAPE-8).
class A:
    def m(self) -> int:
        return 1


class B(A):
    def two(self) -> int:
        return super(B, self).m()

    def held(self) -> int:
        s = super()
        return s.m()

    def nested(self) -> int:
        def inner() -> int:
            return super().m()
        return inner()
