# typing.get_type_hints reads the string "C" of a's aliases in this module, where C is another
# class, not a's C.
from a import A, B


class C:
    def __init__(self) -> None:
        self.w = "s"


def f(x: A, y: B) -> int:
    return 0
