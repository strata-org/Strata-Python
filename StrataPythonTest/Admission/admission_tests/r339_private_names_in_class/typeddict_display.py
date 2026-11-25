# CPython renames the item __k of the TypedDict TD to _TD__k, so t holds a str where TD declares
# an int. The pass rejects the private item; with k for __k, the display is rejected instead.
from typing import TypedDict


class TD(TypedDict):
    __k: int


t: TD = {"_TD__k": "a"}
print(t)
