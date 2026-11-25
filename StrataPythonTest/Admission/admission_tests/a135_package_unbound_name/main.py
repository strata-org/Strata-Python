# In a package's __init__, a read of a name that no scope binds and that names no submodule raises
# NameError, as PyLate v0 models it: admitted.
import pkg
import pkg.sub

print(pkg.f(), pkg.sub.X)
