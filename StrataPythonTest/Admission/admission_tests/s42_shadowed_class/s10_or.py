# A binding of a module class's name in a function, e.g. K = J or a loop or comprehension
# variable K: isinstance(x, K) must not be narrowed by the class K.
# `or`: PyLate thinks the left side is always false and keeps only the right side
class K:
    pass

class J:
    pass

def f() -> None:
    x = J()
    K = J
    y = (not isinstance(x, K)) or "yes"
    z = y * 2
    print(z)

f()
