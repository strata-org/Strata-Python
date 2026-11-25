# The uses of a PySpec model class that the pass admits: a call, a call of a method that the
# model defines (inherited and nested ones too), an annotation, an except type, a class that isinstance
# tests against, an operation on a fresh instance whose special method the model defines, a class
# that another model module imports, and a type alias in an annotation.
from typing import Optional

import lib
from lib import C
from lib import C
from lib2 import R


def f(c: lib.C, d: Optional[lib.D], t: lib.T) -> lib.C:
    return c


fetch = C.fetch(C())
go = lib.D.go(lib.D())
inherited = lib.D.fetch(lib.D())
ping = lib.Outer.Inner.ping(lib.Outer.Inner())
inner_ping = lib.D.N.ping(lib.D.N())
via_var = lib.C.K.go(lib.D())
reexported = R.fetch(C())
c = C()
n = len(C())
b = not lib.D()
s = str(C())
ok = isinstance(c, C) and isinstance(c, (C, lib.D))
try:
    lib.make()
except lib.Err:
    pass
except (lib.Err, ValueError):
    pass


def g(c: lib.C | None, r: R | None) -> int:
    return 1
