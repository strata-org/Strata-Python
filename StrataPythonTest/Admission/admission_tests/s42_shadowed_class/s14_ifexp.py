# A binding of a module class's name in a function, e.g. K = J or a loop or comprehension
# variable K: isinstance(x, K) must not be narrowed by the class K.
class K:
    pass

class J:
    pass

def f() -> None:
    x = J()
    K = J
    y = "yes" if isinstance(x, K) else 0
    z = y * 2
    print(z)

f()
