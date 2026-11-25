# PyLate v0 analyses this module, which imports nothing, and finds that the loop changes the dict's
# keys whenever it runs. a176_pylate_declines_import is the same program with an import of the
# model module, which leaves the rule unchecked.
def grow(d: dict) -> int:
    for k in d:
        d["b"] = 2
    return 0


r = grow({"a": 1})
