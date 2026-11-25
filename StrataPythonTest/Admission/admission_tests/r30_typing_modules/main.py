# A typing alias of another module used as a value runs typing's own code, through a dotted
# module path, an imported module or an imported name. A parameter that a function may also bind
# to such an alias can be any object.
import pkg.a
from pkg import a
from pkg.a import V as W
from typing import Optional

x = isinstance([], pkg.a.V)
y = isinstance([], W)
u = isinstance([], a.V)
z: W = [1]


class K:
    def __getitem__(self, k: object) -> bool:
        return isinstance([], k)


def f(Box: object) -> None:
    if len([]) > 0:
        from pkg.a import V as Box

    class C:
        def m(self, a: Box[Optional]) -> None:
            pass


f(K())
