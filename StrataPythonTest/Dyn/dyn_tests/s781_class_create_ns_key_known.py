# A known wrong result: X's namespace has the key K("zz"), a str subclass instance with the hash of
# "__setattr__". When the class statement creates Y, a subclass of X, CPython looks up the name of
# each of Y's slots along Y's MRO, __setattr__ among them, so X's dict runs K.__eq__, but in
# the model no K.__eq__ runs, and it prints only the last line (docs/PythonToDyn.md §13.5).
# K.__eq__ prints only on its first run, since how often CPython runs it depends on the hash seed.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        global loud
        if loud: loud = False; print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
loud = True
class Y(X): pass
print("made Y")
