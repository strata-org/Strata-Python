# A private name of a class whose name is the subclass's name with leading underscores: both
# rename it alike.
class _C:
    def __init__(self) -> None:
        self.__x = 1


class C(_C):
    def get(self) -> int:
        return self.__x + 1


print(C().get())
