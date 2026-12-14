# type.__new__ compares the __dict__ and __weakref__ that it adds to a class's namespace with the
# keys of the same hash, so a key whose __eq__ is user code runs it. The model stops with a gap at
# such a key, which isn't exactly a str. How many times CPython compares depends on the hash seed,
# so the program prints the names that the creation compared.
class K:
    def __hash__(self):
        return hash("__dict__")
    def __eq__(self, o):
        seen.add(o)
        return False
seen = set()
print("start")
C = type("C", (), {"__module__": __name__, K(): 1})
print("made C, compared with", sorted(seen))
