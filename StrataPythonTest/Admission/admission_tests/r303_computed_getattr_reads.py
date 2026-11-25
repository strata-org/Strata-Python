# In a program that reads attributes by computed names, a read of a name that no type and no
# program class has is rejected: a computed read may give a value of a type that the program's type
# set lacks, e.g. the code object of f, whose co_name CPython reads, or a cell of a closure.
# a178_absent_attribute_plain is the same kind of read in a program without a computed read.
def f() -> int:
    return 1


def outer():
    x = 1

    def inner() -> int:
        return x
    return inner


n = "__co" + "de__"
c = getattr(f, n)
print(c.co_name)
cs = getattr(outer(), "__clo" + "sure__")
print(cs[0].cell_contents)
