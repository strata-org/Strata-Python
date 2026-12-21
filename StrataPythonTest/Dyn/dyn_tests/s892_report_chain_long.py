# A context chain of 1,001 exceptions: the semantics prints a chain of at most 1,000, so it stops
# with a gap. A much longer chain makes CPython's printer run out of C stack, and then it writes the
# repr() of the exception, which may run code of the program.
prev = ValueError(0)
for i in range(1, 1001):
    x = ValueError(i)
    x.__context__ = prev
    prev = x
raise prev
