# A dunder of a program class, or of an instance of one, that no program class of its MRO binds
# before a builtin class is that builtin class's dunder, which the rules don't model as a value, so
# its read is rejected (unmodelled-dunder): D.__len__, D([1]).__len__ and D.__init__ are list's.
class D(list):
    pass


print(D.__len__([1, 2, 3]), D([1]).__len__(), D.__init__([1, 2], [9]))
