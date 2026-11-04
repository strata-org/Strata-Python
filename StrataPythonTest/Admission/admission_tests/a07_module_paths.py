# A submodule through its package, and `from pkg import sub` binding the submodule
# (a07_module_paths.specs).
import pkg.sub
from pkg import sub
import dataclasses

pkg.sub.f()
sub.f()


@dataclasses.dataclass(frozen=True)
class P:
    x: int
