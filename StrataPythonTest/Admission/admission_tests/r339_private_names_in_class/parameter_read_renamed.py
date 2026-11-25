# As parameter_read.py, with the import under another name: the read is rejected all the same.
from dataclasses import dataclass as value_import


class C:
    def get(self, _C__value: int) -> int:
        return __value


print(C().get(3))
