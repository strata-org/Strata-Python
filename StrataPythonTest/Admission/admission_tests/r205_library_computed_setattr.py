# A program that imports a model and writes attributes by computed names may give a program object
# any name, so a read of a name that no type and no program class has is rejected there, as in a
# program without a model (unmodelled-member).
import lib


class A:
    pass


a = A()
name = "fo" + "o"
setattr(a, name, 1)
print(a.foo)
print(lib.make())
