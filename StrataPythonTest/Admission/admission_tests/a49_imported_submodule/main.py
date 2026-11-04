# An import of the submodule pkg.c makes pkg.c the submodule.
import pkg.c

try:
    raise pkg.c.F()
except pkg.c.F:
    print("caught")
