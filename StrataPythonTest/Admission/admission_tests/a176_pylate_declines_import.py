# PyLate v0 doesn't analyse a module with a plain import, here of the model module lib. In
# s51_pylate_reads_module, PyLate v0 finds that the loop changes the dict's keys. Here the same loop
# leaves mutation-during-iteration unchecked, with the reason that PyLate v0 doesn't analyse the
# module.
import lib


def grow(d: dict) -> int:
    for k in d:
        d["b"] = 2
    return 0


r = grow({"a": 1})
