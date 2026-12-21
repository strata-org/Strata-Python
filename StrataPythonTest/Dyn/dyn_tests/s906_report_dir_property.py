# An AttributeError on a property: the suggestion's dir() of it runs no code of the program.
def g(self):
    return 1
p = property(g)
print("before")
p.colour
