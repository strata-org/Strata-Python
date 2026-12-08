# A class-body comprehension binds a cell for a name that a method writes in the function around the class.
def outer():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        def m(self):
            nonlocal x
            x = 7
            return x
    try:
        r = C().m()
    except NameError as e:
        r = ("NameError", str(e))
    return C.fs[0](), r, x
print(outer())
