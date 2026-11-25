# A program whose loop calls a recursion twice and makes a slice after each call: the plain run ends
# with the RecursionError of the second call, in the same frames as that of the first. For the test
# that inventory_coverage.py's traced run, whose instruments add frames, gets as deep as the plain
# run and makes the slice, which it reports (AdmissionTest).
def down(n):
    return down(n - 1) if n else 0


for k in (990, 100000):
    down(k)
    s = slice(1, 2)
