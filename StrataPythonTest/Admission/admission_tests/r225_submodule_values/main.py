# A module is rejected as a value also when an attribute chain reads it: the program's pkg.sub
# and lib.sub of a spec (r225_submodule_values.specs), each after its import, and pkg in
# getattr(pkg, "sub"). A chain that reads a member of the module stays admitted.
import pkg.sub
import lib.sub

y = [pkg.sub]
z = (lib.sub,)
w = getattr(pkg, "sub")
print(pkg.sub.f(), lib.sub.f(), y, z, w)
