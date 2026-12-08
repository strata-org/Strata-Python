# Two class-body comprehensions, the second one's lambda reads the name that the first one binds: rejected, though CPython agrees with the model here.
def outer():
    x = 0
    class C:
        fs = [lambda: x for x in range(3)]
        ys = [(lambda: x)() for _ in range(1)]
    return C.fs[0](), C.ys
try:
    print(outer())
except NameError as e:
    print("NameError", e)
