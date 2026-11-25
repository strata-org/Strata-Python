# As typeddict_display.py, with the item declared on a base class, which names it _Base__k.
from typing import TypedDict


class Base(TypedDict):
    __k: int


class TD(Base):
    pass


t: TD = {"_Base__k": "a"}
print(t)
