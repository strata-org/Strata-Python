# A global that shadows a builtin, read in a function; after `del`, the read finds the builtin.
def len(x):
    return 42


def f():
    return len([1, 2])


print(f())
del len
print(f())
try:
    del len
except NameError as e:
    print(repr(e))
