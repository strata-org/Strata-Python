# A class body may bind a builtin's name only as a method that nothing outside the method bodies
# reads (REFL-3): not a decorator, a default, a comprehension in a default, or a class-level
# statement.
class Decorated:
    def property(self) -> int:
        return 1

    @property
    def x(self) -> int:
        return 2


class Defaulted:
    def len(self) -> int:
        return 5

    def m(self, k=len("ab")) -> int:
        return k


class KeywordOnly:
    def len(self) -> int:
        return 5

    def m(self, *, k=len("ab")) -> int:
        return k


class Comprehension:
    def range(self) -> list[int]:
        return [7]

    def m(self, k=[i for i in range(3)]) -> list[int]:
        return k


class Statement:
    def len(self) -> int:
        return 5

    n = len([1])
