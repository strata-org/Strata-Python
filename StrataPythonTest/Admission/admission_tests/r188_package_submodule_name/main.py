# In a package's __init__, a read of a name that no scope binds raises NameError only until
# something imports the submodule of that name, which binds it in the package: such a read is
# rejected (rebinding).
import pkg

print(pkg.f())
import pkg.sub

print(pkg.f())
