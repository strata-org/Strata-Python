# S's base X has the key K("zz"), a str subclass instance with the hash of "__getattribute__".
# After del S.__getattr__, CPython looks up __getattribute__ and __getattr__, the names of the
# slots that __getattr__ fills, along S's MRO, so X's dict runs K.__eq__, which prints its line
# on its first run only.
# The model stops with a gap when it makes X.
loud = False
class K(str):
    def __hash__(self): return hash("__getattribute__")
    def __eq__(self, other):
        global loud
        if loud:
            loud = False
            print("K.__eq__ runs")
        return str.__eq__(self, other)
X = type("X", (), {"__module__": "__main__", K("zz"): 1})
class S(X):
    def __getattr__(self, n): return 1
loud = True
del S.__getattr__
print("deleted S.__getattr__")
