"""`private-name`: a private name (`__x`) inside a class body.

CPython renames such a name to `_C__x` in the class body and its methods, which PyLate v0's
reader doesn't model: reading `self.__x` would find a field that CPython names otherwise.
"""


class C:
    def __init__(self) -> None:
        self.__x = 1

    def get(self) -> int:
        return self.__x


c = C()
v = c.get()
