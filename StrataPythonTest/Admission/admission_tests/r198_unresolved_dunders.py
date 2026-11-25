# A dunder read on a value whose type the syntax doesn't show is rejected (unmodelled-dunder): the
# value may be of a builtin type whose dunder the rules don't model, e.g. a parameter or a caught
# exception.
def f(x):
    return x.__len__()


print(f([1, 2]))
try:
    raise ValueError("v")
except ValueError as e:
    print(e.__str__())
