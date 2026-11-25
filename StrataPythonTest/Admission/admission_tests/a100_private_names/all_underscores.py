# A class named only with underscores, whose private names stay as written.
class ___:
    def __init__(self) -> None:
        self.__x = 1


o = ___()
print(o.__x + 1)
