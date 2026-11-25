# A keyword-only parameter's default that is a value of its annotation. PyLate v0's reader refuses
# keyword-only parameters, so it doesn't analyse this module.
def g(*, a: int = 1, b: str = "s") -> int:
    return a
