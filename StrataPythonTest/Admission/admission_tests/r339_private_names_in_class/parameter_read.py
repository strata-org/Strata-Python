# In a method of C, CPython reads __value as _C__value, the parameter, not the module's import.
# The pass rejects the read.
from dataclasses import dataclass as __value


class C:
    def get(self, _C__value: int) -> int:
        return __value


print(C().get(3))
