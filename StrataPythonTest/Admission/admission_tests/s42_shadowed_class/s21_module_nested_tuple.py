# A comprehension's variable K at module level, inside a nested tuple of classes.
class K:
    pass


class J:
    pass


x = J()
d = {"a": 1, "b": 2}
for k in d:
    ys = [1 for K in [J] if isinstance(x, ((K,),)) and d.pop("b")]
print(d)
