# A program whose recursion ends with the RecursionError of the gate's trace function, after which a
# finally block makes a slice that only the locals of its frame hold. For the test that
# inventory_coverage.py reports that the trace stopped before the run ended: the recorder got a
# value after the trace function stopped (AdmissionTest).
def r(n):
    try:
        return r(n + 1)
    finally:
        if n == 0:
            for t in map(slice, [1]):
                pass


r(0)
