# A gate input that recurses without end in a function that depends on whether a trace function is
# set: both runs end with an uncaught RecursionError, in different frames. For the test that
# inventory_coverage.py reports that the trace stopped before the run ended (AdmissionTest).
import sys


def a(n):
    return a(n + 1)


def b(n):
    return b(n + 1)


(a if sys.gettrace() is None else b)(0)
