# A class-body comprehension binds a cell for a name that an earlier method reads from the function around the class.
def outer():
    x = 0
    class C:
        def m(self):
            return x
        fs = [lambda: x for x in range(3)]
    try:
        r = C().m()
    except NameError as e:
        r = ("NameError", str(e))
    return C.fs[0](), r, x
print(outer())
