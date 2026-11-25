# PyLate v0 analyses double from its annotation alone, and assumes that x is exactly an int, not of
# a subclass of int (param-exact-class). No stage checks this, so the module gets no facts.
def double(x: int) -> int:
    return x * 2


y = double(3)
