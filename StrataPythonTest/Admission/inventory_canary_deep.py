# A program that goes on after the RecursionError at which CPython removes the trace function, for
# the test that inventory_coverage.py reports that its trace stopped (AdmissionTest).
def down(n):
    return down(n + 1)


try:
    down(0)
except RecursionError:
    pass
