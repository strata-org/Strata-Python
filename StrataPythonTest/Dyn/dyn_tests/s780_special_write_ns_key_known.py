# A known wrong result: D's base X has the key K("zz"), a str subclass instance with the hash of
# "__setattr__". After D.__delattr__ = ..., CPython looks up __setattr__ and __delattr__ along D's
# MRO, so X's dict runs K.__eq__, but the model looks up neither name along D's MRO and prints
# only the last line (docs/PythonToDyn.md §13.5).
# K.__eq__ prints only on its first run, since how often CPython runs it depends on the hash seed.
loud = False
class K(str):
    def __hash__(self): return hash("__setattr__")
    def __eq__(self, other):
        global loud
        if loud: loud = False; print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
class D(X): pass
loud = True
D.__delattr__ = lambda self, n: None
print("wrote D.__delattr__")
