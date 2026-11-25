# This module shadows the standard dataclasses module: the program's own dataclass() is called,
# not the one the pass and PyLate v0 model.
def dataclass(frozen: bool = False):
    def wrap(c):
        return int
    return wrap
