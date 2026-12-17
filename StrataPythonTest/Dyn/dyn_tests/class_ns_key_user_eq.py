# A class namespace with a key of a user class whose hash is that of "__dict__": CPython compares
# the key with "__dict__" when type.__new__ adds that name, so the key's __eq__ runs; the model
# stops with a gap at the class's creation.
class K:
    def __hash__(self):
        return hash("__dict__")
    def __eq__(self, other):
        print("eq", other)
        return False
print("start")
C = type("C", (), {"__module__": __name__, K(): 1})
print("made")
