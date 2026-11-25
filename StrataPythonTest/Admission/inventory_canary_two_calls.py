# A program that makes a slice between two calls of one recursion, the second too deep, which ends
# in the same frames as the first would. For the test that inventory_coverage.py's traced run, whose
# instruments add frames, gets as deep as the plain run in the first call and makes the slice, which
# it reports (AdmissionTest).
def down(n):
    return down(n - 1) if n else 0


down(990)
s = slice(1, 2)
down(100000)
