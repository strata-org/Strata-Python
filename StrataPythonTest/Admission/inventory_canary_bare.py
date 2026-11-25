# A program that recurses close to CPython's limit inside a try with a bare except, which would hide
# a RecursionError, then makes a slice. For the test that inventory_coverage.py's traced run, whose
# instruments add frames, gets as deep as the plain run and makes the slice, which it reports
# (AdmissionTest).
def down(n):
    if n == 0:
        return 0
    return down(n - 1)


try:
    down(990)
    s = slice(1, 2)
except:  # noqa: E722 - the canary needs a handler that catches the RecursionError
    pass
