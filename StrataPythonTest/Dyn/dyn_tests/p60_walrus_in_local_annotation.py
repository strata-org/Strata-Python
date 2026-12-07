# CPython 3.12 never evaluates an annotated assignment's annotation in a function body, but its
# symbol table still visits it. So the walrus makes `y` local to `f`, and `return y` raises
# UnboundLocalError instead of reading the global `y`.
y = 5


def f():
    x: (y := 1) = 2
    return y


try:
    f()
except UnboundLocalError as e:
    print("UnboundLocalError", e)
