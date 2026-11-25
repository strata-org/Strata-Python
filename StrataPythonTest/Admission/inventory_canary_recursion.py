# A program that recurses close to CPython's limit, then makes a slice. For the test that
# inventory_coverage.py's traced run, whose instruments add frames, gets as deep as the plain run
# and makes the slice, which it reports (AdmissionTest).
def down(n):
    if n == 0:
        return 0
    return down(n - 1)


r = down(990)
print(slice(1, 2))
