# The set made in the loop body folds the loop's earlier allocation, and update still marks
# the iterator: CPython raises RuntimeError, so mutation-during-iteration is not checked.
s = {"a", "b"}
for k in s:
    s.update({"z"})
