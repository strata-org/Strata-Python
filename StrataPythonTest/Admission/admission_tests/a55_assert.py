# PyLate v0 models both outcomes of an assert, assuming a run without python -O or
# PYTHONOPTIMIZE, as the translator does: a true condition continues, and a false one raises
# AssertionError. The assert assumes nothing that a later stage must check, so no unchecked
# reason comes from PyLate v0's run.
x = len([1])
assert x == 1
