# A program that writes an attribute by a computed name may give any object any name, so a read of
# a name that no type and no program class has is rejected there (unmodelled-member).
class A:
    pass


a = A()
name = "fo" + "o"
setattr(a, name, 1)
print(a.foo)
