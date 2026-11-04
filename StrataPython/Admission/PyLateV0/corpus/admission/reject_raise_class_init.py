"""`use-before-def`: `raise E` runs `E.__init__`, which calls a later def.

CPython raises NameError in `__init__`.
"""
class E(Exception):
    def __init__(self) -> None:
        g()


try:
    raise E
except E:
    pass


def g() -> None:
    pass
