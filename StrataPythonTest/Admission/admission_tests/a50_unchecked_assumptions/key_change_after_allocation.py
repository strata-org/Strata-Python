# The list made in the loop body folds the loop's earlier allocation, and the store still
# marks the iterator: CPython raises RuntimeError, so mutation-during-iteration is not checked.
d = {"a": 1, "b": 2}
for k in d:
    t = [k]
    d["z" + k] = 1
