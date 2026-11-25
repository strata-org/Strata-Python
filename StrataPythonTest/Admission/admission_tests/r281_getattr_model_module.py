# getattr whose object is a PySpec model module is rejected (r281_getattr_model_module.specs):
# the module is an argument there, not the base of an attribute read, so no rule would check what
# getattr(lib, "sub") gives, e.g. the open Any of f().
import lib.sub

x = getattr(lib, "sub").f()
y = getattr(getattr(lib, "sub"), "f")()
print(x, y)
