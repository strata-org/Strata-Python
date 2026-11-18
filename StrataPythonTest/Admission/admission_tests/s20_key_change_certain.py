# d is not empty and the loop adds a key that d doesn't have, so CPython certainly raises
# RuntimeError at the loop's next step.
d = {"a": 1}
for k in d:
    d["b"] = 2
