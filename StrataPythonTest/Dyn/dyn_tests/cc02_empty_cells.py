# A captured variable without a value: a read in a nested function raises NameError, a read in its
# own function UnboundLocalError, and del of it fails the same way.
def free_read():
    def g():
        return x
    try:
        g()
    except NameError as e:
        print(type(e).__name__, e)
    x = 1
    return g()
print(free_read())

def own_read():
    def g():
        return x
    try:
        print(x)
    except UnboundLocalError as e:
        print(type(e).__name__, e)
    x = 2
    return g()
print(own_read())

def deleted():
    x = 3
    def g():
        return x
    del x
    try:
        g()
    except NameError as e:
        print(type(e).__name__, e)
    try:
        del x
    except UnboundLocalError as e:
        print(type(e).__name__, e)
    x = 4
    return g()
print(deleted())

def nonlocal_del():
    y = 1
    def k():
        nonlocal y
        del y
    k()
    try:
        k()
    except NameError as e:
        print(type(e).__name__, e)
    try:
        print(y)
    except UnboundLocalError as e:
        print(type(e).__name__, e)
nonlocal_del()

def param(a, *rest, kw=5, **more):
    def g():
        return a, rest, kw, more
    a = a + 1
    return g()
print(param(1, 2, kw=6, z=7))
