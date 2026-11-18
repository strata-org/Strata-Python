# The loop empties a dict that isn't empty, so CPython certainly raises RuntimeError at the loop's
# next step.
d = {"a": 1}
for k in d:
    d.clear()
