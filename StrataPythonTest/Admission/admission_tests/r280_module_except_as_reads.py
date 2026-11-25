# A module-level `except E as e` deletes the module's global e when the clause ends, so a read of
# e outside the bodies of the handlers that bind it is rejected: at the module level, in a
# function as a free name, and in a comprehension. CPython raises NameError at each read. A read
# inside the handler's body stays admitted (k).
e = 5
try:
    raise ValueError()
except ValueError as e:
    pass
print(e)

try:
    raise KeyError()
except KeyError as k:
    print(k)

try:
    raise TypeError()
except TypeError as t:
    pass


def get_t() -> object:
    return t


try:
    raise IndexError()
except IndexError as c:
    pass
cs = [c for _ in range(1)]
