# isinstance(a, object) holds for an instance of a program class, so the loop certainly adds a key.
class A:
    pass


a = A()
d = {"a": 1}
for k in d:
    if isinstance(a, object):
        d["z"] = 1
