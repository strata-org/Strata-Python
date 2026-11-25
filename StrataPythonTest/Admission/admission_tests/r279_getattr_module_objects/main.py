# getattr and hasattr whose object is a module are rejected: the module is an argument of the
# call there, not the base of an attribute read. This holds for a CPython module (typing), a
# program module (pkg) and the module of a spec (lib, r279_getattr_module_objects.specs), also
# when the call's result is the base of an attribute read.
import typing
import pkg.sub
import lib.sub

a = getattr(typing, "Optional")
b = hasattr(typing, "List")
c = getattr(pkg, "sub").f()
d = getattr(lib, "sub").f()
e = getattr(getattr(lib, "sub"), "f")()
print(a, b, c, d, e)
