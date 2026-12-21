# An AttributeError on a class: the suggestion's dir() of the class runs no code of the program.
class B:
    color = 1
class C(B):
    pass
print("before")
C.colour
