# PyLate v0's reader refuses a mutable default value, so no analysis-based rule is claimed checked
# but model-special-methods, which no model value reaches here.
def f(x: list = []) -> int:
    x.append(1)
    return len(x)


r = f()
