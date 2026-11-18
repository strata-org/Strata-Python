# A binding of a module class's name in a function, e.g. K = J or a loop or comprehension
# variable K: isinstance(x, K) must not be narrowed by the class K.
# a local named like a program class holds another program class
class K:
    pass

class J:
    pass

def f() -> None:
    x = J()
    K = J
    y = isinstance(x, K) and "yes"
    z = y * 2
    print(z)

f()
