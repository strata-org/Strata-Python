# A class namespace with an int key: CPython makes the class, and the model stops with a gap at
# its creation, as for every key that isn't exactly a str.
C = type("C", (), {"__module__": __name__, 1: "one", "x": 2})
print("made", C.x)
