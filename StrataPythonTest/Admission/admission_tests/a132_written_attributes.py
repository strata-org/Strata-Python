# A name that the program writes as an attribute, here outside the class, counts as one that a
# program object has: hasattr(a, "y") is admitted.
class A:
    pass


a = A()
a.y = 1
print(a.y, hasattr(a, "y"))
