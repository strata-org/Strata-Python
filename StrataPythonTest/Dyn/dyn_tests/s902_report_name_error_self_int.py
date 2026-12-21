# A NameError in a function whose self is an int: the suggestion's hasattr(1, "totl") runs no code
# of the program.
def m(self):
    return totl
print("before")
m(1)
