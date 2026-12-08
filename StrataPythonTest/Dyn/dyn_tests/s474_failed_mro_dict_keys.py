# A missing key of the __dict__ of a class whose metaclass's mro() raised raises KeyError, as in
# CPython, which puts the class's __weakref__ and __dict__ descriptors into its namespace only
# after its MRO is set.
stash = []
class M(type):
    def mro(cls):
        stash.append(cls)
        raise ValueError("no mro")
try:
    class F(metaclass=M):
        x = 1
except ValueError as e:
    print("ValueError", e)
F = stash[0]
d = F.__dict__
for k in ['x', 'zzz', '__module__', '__hash__', '__weakref__', '__dict__']:
    try:
        print(k, repr(d[k]))
    except KeyError as e:
        print(k, "KeyError", e)
