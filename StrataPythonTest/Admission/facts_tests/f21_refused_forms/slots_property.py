# A __slots__ entry that hides a property of a base.
class A:
    @property
    def v(self) -> int:
        return 1


class B(A):
    __slots__ = ("v",)


def run(flag: bool) -> str:
    t = "s"
    try:
        t = B().v
        if flag:
            raise AttributeError
    except AttributeError:
        u = t + t
        return "handled"
    return "done"


print(run(True))
