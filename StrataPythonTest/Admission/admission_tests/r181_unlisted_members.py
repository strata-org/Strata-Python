# A read of an attribute that the list of builtins doesn't hold is rejected (unmodelled-member): on a
# receiver whose type the syntax shows, float.hex and frozenset.copy; on a parameter, whose type it
# doesn't show, every type of the program's that has the name must have it in the list, so x.hex()
# reads float.hex and x.copy() frozenset.copy. A name bound twice gives its reads no type.
def f(x) -> None:
    print(x.hex(), x.copy())


s = 1.5
print(s.hex(), (2.5).hex(), frozenset([1]).copy())
xs = [1]
xs = [2]
print(xs.copy())
f(1.5)
