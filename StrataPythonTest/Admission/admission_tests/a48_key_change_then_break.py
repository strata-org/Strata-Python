# The loop adds a key and then stops, so CPython 3.12 raises no RuntimeError: the program keeps
# mutation-during-iteration, and PyLate v0 finds no violation of it.
d = {"a": 1}
for k in d:
    d["b"] = 2
    break
