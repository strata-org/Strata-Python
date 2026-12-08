# A class-body comprehension binds a cell for a name that a lambda of the body reads from the function around the class.
def outer():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        h = lambda: x
    try:
        r = C.h()
    except NameError as e:
        r = ("NameError", str(e))
    return C.fs[0](), r
print(outer())
