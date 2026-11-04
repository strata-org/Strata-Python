# The hash rules follow the callee through aliases and modules, and any value of unsafe_hash
# but a literal False.
import dataclasses
from dataclasses import dataclass as dc


@dc(unsafe_hash=True)
class A:
    pass


@dataclasses.dataclass(unsafe_hash=1)
class B:
    pass


@dataclasses.dataclass(**{"unsafe_hash": True})
class D:
    pass
