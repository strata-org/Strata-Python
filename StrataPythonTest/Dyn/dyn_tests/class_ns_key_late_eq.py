# A class namespace with a key of a str subclass that gets its __eq__ only after the class is made:
# CPython still runs that __eq__ when a deletion of a special name looks up the slot's names along
# a subclass's MRO, so the model stops with a gap at the class's creation, whatever the key's class
# defines then.
class K(str):
    def __hash__(self):
        return hash("__getattribute__")
X = type("X", (), {"__module__": __name__, K("zz"): 1})
print("X made")
class S(X):
    def __getattr__(self, n):
        return 1
def late(self, other):
    print("late K.__eq__ runs", other)
    return str.__eq__(self, other)
K.__eq__ = late
del S.__getattr__
print("deleted")
