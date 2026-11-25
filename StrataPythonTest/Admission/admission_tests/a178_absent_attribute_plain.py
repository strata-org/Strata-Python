# In a program that reads and writes attributes by literal names only, a read of a name that no type
# and no program class has raises AttributeError, and is admitted. r303_computed_getattr_reads has
# such reads in a program with a computed read.
def g(v):
    try:
        return v.co_name
    except AttributeError:
        return 0


print(g(1))
