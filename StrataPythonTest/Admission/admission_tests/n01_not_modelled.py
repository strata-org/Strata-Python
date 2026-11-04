# Constructs that PyHard doesn't support yet: unmodelled modules, members, builtins and
# dunders, a computed getattr, and a user __eq__.
import json
from typing import overload
from mylib import Client


class Key:
    def __eq__(self, other) -> bool:
        return True

    def __aiter__(self):
        return self


name = "x"
xs = sorted([3, 1])
v = getattr(Key(), name)
try:
    pass
except ValueError as e:
    c = e.__context__
