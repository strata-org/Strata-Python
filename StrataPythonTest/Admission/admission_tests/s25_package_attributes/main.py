# pkg.q reads the package's attribute q, which only an import of the submodule pkg.q sets to it.
# In CPython 3.12, b is pkg's own value 5, so "except b.E" raises AttributeError; pkg.c raises it
# too, because nothing imports pkg.c.
import pkg
from pkg import b

try:
    raise ValueError("v")
except b.E:
    pass
except pkg.c.F:
    pass
except ValueError:
    pass
