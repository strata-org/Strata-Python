# A module-level `del` of a name deletes one of the module's globals (rigid-shapes), also in a
# tuple or a list target, and of a def that a function still calls: f() raises NameError. A `del`
# in a function's body deletes a local.
x = 1
y = 2
z = 3
del x
del (y,)
del [z]


def g() -> int:
    return 1


def f() -> int:
    return g()


def h() -> int:
    w = 1
    del w
    return 0


del g
print(h(), f())
