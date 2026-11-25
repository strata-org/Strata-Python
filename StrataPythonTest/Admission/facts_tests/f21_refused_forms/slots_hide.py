# A __slots__ entry that hides a method of a base.
class A:
    def get(self) -> int:
        return 1


class B(A):
    __slots__ = ("get",)


def run() -> int:
    try:
        return B().get()
    except AttributeError:
        return 0


r = run()
