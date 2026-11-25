# A dataclass gets an __init__ with a parameter for each field, so outside code may pass it an
# instance of an open model class, e.g. W(lib.C()).get(): each such field is rejected as a
# parameter is, also inside a container, and also when @dataclass is spelled through an alias.
import dataclasses as d
from dataclasses import dataclass
from dataclasses import dataclass as dc
import lib


@dataclass(frozen=True)
class W:
    c: lib.C

    def get(self) -> int:
        r = self.c.m()
        return 0


@dataclass(frozen=True)
class V:
    cs: list[lib.C]

    def get(self) -> int:
        r = self.cs[0].m()
        return 0


@dc(frozen=True)
class X:
    c: lib.C

    def get(self) -> int:
        r = self.c.m()
        return 0


@d.dataclass(frozen=True)
class Y:
    c: lib.C

    def get(self) -> int:
        r = self.c.m()
        return 0
