# In class C's body, CPython reads _C__n as the field __n, which C's body binds as _C__n. The pass
# rejects a read spelled as CPython renames a private name in the class.
from dataclasses import dataclass


@dataclass(frozen=True)
class C:
    __n: int = 5

    def get(self, d: int = _C__n) -> int:
        return d


print(C().get())
