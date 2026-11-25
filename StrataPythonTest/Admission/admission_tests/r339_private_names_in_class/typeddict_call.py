# As typeddict_display.py, with a call of the TypedDict.
from typing import TypedDict


class TD(TypedDict):
    __k: int


t = TD(_TD__k="a")
print(t)
