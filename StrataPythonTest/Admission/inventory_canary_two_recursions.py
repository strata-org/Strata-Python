# A program that makes a slice between two recursions, the second without end. For the test that
# inventory_coverage.py's traced run, whose instruments add frames, gets as deep as the plain run in
# the first recursion and makes the slice, which it reports (AdmissionTest).
def down(n):
    if n == 0:
        return 0
    return down(n - 1)


def forever(n):
    return forever(n + 1)


down(990)
s = slice(1, 2)
forever(0)
