# A read by a computed name may give a value of a type that the program's type set lacks, here a
# tuple of cells. The program reads no attribute of it, so it is admitted.
def outer():
    x = 1

    def inner() -> int:
        return x
    return inner


g = outer()
n = "__clo" + "sure__"
cs = getattr(g, n)
print(len(cs))
