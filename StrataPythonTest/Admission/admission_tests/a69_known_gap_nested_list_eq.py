# A known precision gap: PyLate v0 gives the comparison of two lists of lists a TypeError that
# CPython never raises. The comparison's site reports it, and the run also has the normal
# outcome, so no reason comes from the run: the extra exception path is imprecise, not unsound.
x = [[1]]
y = [[2]]
b = x == y
