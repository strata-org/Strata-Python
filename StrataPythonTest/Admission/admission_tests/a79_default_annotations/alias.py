# A default that is a value of an alias of a typing form, OI = Optional[int]. PyLate v0's reader
# refuses int as a value there, so it leaves this module's rules unchecked.
from typing import Optional

OI = Optional[int]


def h(a: OI = None, b: OI = 3) -> int:
    return 0
