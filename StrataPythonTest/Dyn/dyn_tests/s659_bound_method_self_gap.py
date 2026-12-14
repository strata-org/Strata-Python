# == of two method-wrappers of int's __add__, each bound to the int 5: CPython compares the selves
# by identity, which the model doesn't know for two equal ints: a gap.
print("start")
print((5).__add__ == (5).__add__)
