# A known wrong result: S's base X has the key K("zz"), a str subclass instance with the hash of
# "__getattribute__". After del S.__getattr__, CPython looks up __getattribute__ and __getattr__,
# the names of the slots that __getattr__ fills, along S's MRO, so X's dict runs K.__eq__, which
# prints its line on its first run only, but the model doesn't run K.__eq__ and prints only the
# last line (docs/PythonToDyn.md §13.5).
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
