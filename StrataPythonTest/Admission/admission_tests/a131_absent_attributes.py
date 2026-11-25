# A read of a name that no type and no program class has raises AttributeError, as PyLate v0
# models it: as a plain read and as getattr with two arguments, it is admitted.
class A:
    pass


try:
    A().nosuch
except AttributeError as e:
    print(e.name)
try:
    getattr(A(), "nosuch")
except AttributeError:
    print("AttributeError")
