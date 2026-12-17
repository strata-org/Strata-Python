# A class namespace with a key of a str subclass whose hash is that of "__setattr__": CPython
# compares the key with the slot names that it looks up along the MRO of the class, and of each
# class made on it, so the key's __eq__ runs; the model stops with a gap at the class's creation.
class K(str):
    def __hash__(self):
        return hash("__setattr__")
    def __eq__(self, other):
        print("K.__eq__ runs", other)
        return str.__eq__(self, other)
X = type("X", (), {"__module__": __name__, K("zz"): 1})
print("X made")
class Y(X):
    pass
print("Y made")
