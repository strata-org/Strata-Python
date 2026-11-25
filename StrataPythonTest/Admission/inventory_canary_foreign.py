# A gate input whose traced run alone gets the repr of a list nested too deeply, which raises a
# RecursionError at CPython's limit of C recursion. For the test that inventory_coverage.py reports
# a traced run that may raise RecursionError where the plain run doesn't (AdmissionTest).
import sys

x = []
for _ in range(100000):
    x = [x]
if sys.gettrace() is not None:
    try:
        repr(x)
    except RecursionError:
        pass
