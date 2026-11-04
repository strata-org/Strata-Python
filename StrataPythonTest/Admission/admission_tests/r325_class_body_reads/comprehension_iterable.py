# The comprehension's first iterable, [value], runs in the class body, before C binds value, so
# it holds dataclasses.dataclass (hashing).
from dataclasses import dataclass as value


class C:
    def m(self, d=[x for x in [value]]) -> None:
        pass

    def value(self) -> int:
        return 7
