# PyLate v0 analyses this module in full, so no unchecked reason comes from its run.
def add(a, b):
    return a + b


n = add(1, 2)


# Formatting and ordering containers of plain values, and exceptions of plain values, run no
# code of the program.
def show() -> str:
    xs = [1, [2]]
    e = ValueError("bad")
    s = str(xs) + f"{xs}" + "%s" % (xs,) + "{}".format(xs) + str(e)
    print(xs, e)
    ys = [x for x in [1, 2]]
    return s + str([1] < [2]) + str((1,) < (2,)) + str(ys)


t = show()
