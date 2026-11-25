# A program that makes a slice only inside a list that C code fills, which no expression of the
# program evaluates to: only the look into each container sees it, for the test that
# inventory_coverage.py reports it (AdmissionTest).
xs = list(map(slice, [1], [2]))
