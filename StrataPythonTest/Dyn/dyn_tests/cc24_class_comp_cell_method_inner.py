# A class-body comprehension binds a cell for a name that a method's inner function reads from the function around the class.
def outer():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        def m(self):
            def inner():
                return x
            return inner()
    try:
        r = C().m()
    except NameError as e:
        r = ("NameError", str(e))
    return C.fs[0](), r
print(outer())
