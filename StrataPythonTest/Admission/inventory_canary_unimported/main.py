# The module that runs first, which doesn't import other: only a run of other by its own import
# sees the slice that it makes, for the test that inventory_coverage.py reports it (AdmissionTest).
x = 1
