# As spelled_x.py, with the unused function's alias spelled Z.
from typing import List
X = List
print(X)


def unused() -> None:
    from typing import TypedDict as Z
