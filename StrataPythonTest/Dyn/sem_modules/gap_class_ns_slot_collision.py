# type.__new__ looks up the name of each special method that has a slot, such as __repr__, along
# the new class's MRO, whether or not the class defines it, and compares it with the keys of the
# same hash, so a key whose __eq__ is user code runs it. The model stops with a gap at such a key,
# which isn't exactly a str. How many times CPython compares depends on the hash seed, so the
# program prints the names that each creation compared.
class K:
    def __hash__(self):
        return hash("__repr__")
    def __eq__(self, o):
        seen.add(o)
        return False
seen = set()
print("start")
C = type("C", (), {"__module__": __name__, K(): 1})
print("made C, compared with", sorted(seen))
seen.clear()
class D(C):
    pass
print("made D, compared with", sorted(seen))
