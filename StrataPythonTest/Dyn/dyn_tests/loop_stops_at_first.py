# A loop over a value's members stops where CPython stops: a hash at the first unhashable member, a
# comparison at the first members that differ, so later members' dunders never run.
class X:
    def __hash__(self):
        print("hash X")
        return 1
    def __eq__(self, o):
        print("eq X")
        return True
try:
    hash((1, [2], X()))
except TypeError:
    print("TypeError")
o = X()
print((o, 1, X()) == (o, 2, X()))
print((o, X()) < (o, X(), 1))
