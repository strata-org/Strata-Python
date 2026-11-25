# A program that writes attributes by computed names may give any object any name, so getattr
# without a default of a name that no type and no program class has is rejected there
# (unmodelled-member).
class A:
    pass


a = A()
name = "fo" + "o"
setattr(a, name, 1)
print(getattr(a, "foo"))
