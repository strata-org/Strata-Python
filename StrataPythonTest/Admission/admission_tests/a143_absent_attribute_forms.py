# getattr with a default and hasattr raise no AttributeError: they keep CPython's meaning, the
# default or the attribute's value, and False or True. So they are admitted with a name that no
# type and no program class has, also in a program that writes attributes by computed names, where
# the object may have the name.
class A:
    pass


a = A()
name = "no" + "such"
setattr(a, name, 1)
print(getattr(a, "nosuch", 0), hasattr(a, "nosuch"), getattr(A(), "other", 0), hasattr(A(), "other"))
