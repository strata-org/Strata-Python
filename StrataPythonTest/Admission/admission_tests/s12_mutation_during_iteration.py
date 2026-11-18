# PyLate v0 finds that the loop may change the dict's keys while it iterates it.
def grow(d: dict) -> int:
    for k in d:
        d["b"] = 2
    return 0


r = grow({"a": 1})
