# Only a name that is the second argument of isinstance or issubclass, or an element of a tuple
# display there, is a use as a type: int passed to a call inside that argument is a value, which
# conv calls (unmodelled-builtin).
def conv(c):
    print(c("5") + 1)
    return str


print(isinstance(1, (bool, conv(int))))
