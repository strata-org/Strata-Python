# A program that makes a slice, a value of a type that the admission pass's table of types lacks,
# only as a loop target, which no expression of the program evaluates: only the trace of each
# frame's locals sees it, for the test that inventory_coverage.py reports it (AdmissionTest).
for t in map(slice, [1], [2]):
    pass
