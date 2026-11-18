# A binding of a module class's name in a function, e.g. K = J or a loop or comprehension
# variable K: isinstance(x, K) must not be narrowed by the class K.
# the pruned right side of `and` changes the dict's keys during the loop
class K:
    pass

class J:
    pass

def f() -> None:
    x = J()
    K = J
    d = {"a": 1, "b": 2}
    for k in d:
        r = isinstance(x, K) and d.pop("b")
    print(d)

f()
