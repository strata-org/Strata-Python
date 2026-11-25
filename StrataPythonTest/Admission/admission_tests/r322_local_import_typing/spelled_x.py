# The module-level X is typing.List, whatever the function unused imports as X: the read print(X)
# uses typing.List as a value (unmodelled-member), as in other_spelling.py, where only the local
# alias differs.
from typing import List
X = List
print(X)


def unused() -> None:
    from typing import TypedDict as X
