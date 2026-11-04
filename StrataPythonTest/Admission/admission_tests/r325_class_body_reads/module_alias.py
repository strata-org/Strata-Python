# The default d=dc is the module dataclasses, read before C binds dc: the read may get a module or
# a function (rebinding).
import dataclasses as dc


class K:
    pass


class C:
    def m(self, d=dc) -> None:
        d.dataclass(K, eq=True, unsafe_hash=True)

    def dc(self) -> int:
        return 7


C().m()
print(len({K(), K()}))
