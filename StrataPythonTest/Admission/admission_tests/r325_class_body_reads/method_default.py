# The default x=value is dataclasses.dataclass used as a value, read before C binds value (hashing).
from dataclasses import dataclass as value


class C:
    def m(self, x=value) -> int:
        return 1

    def value(self) -> int:
        return 1
