# A class-body comprehension binds a cell for a name that a nested class reads from the function around the class.
def outer():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        class D:
            y = x
    return C.fs[0](), C.D.y
try:
    print(outer())
except NameError as e:
    print("NameError", e)
