# getattr on a PySpec model class and module, rejected as the attribute reads that it makes.
import lib
from lib import C

x = getattr(C, "extra")
f = getattr(lib, "make")
n = getattr(lib, "make")()
y = getattr(C, "get", None)
