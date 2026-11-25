# A read of a name that no scope binds is admitted only as a NameError that PyLate v0 models: a
# builtin that the list doesn't hold, e.g. ascii or exit, and a module dunder, e.g. __file__, stay
# rejected (unmodelled-builtin, unmodelled-dunder).
try:
    print(ascii, exit, __file__)
except NameError:
    print("NameError")
