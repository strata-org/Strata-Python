# A dunder read on a receiver that may be a builtin class is rejected (unmodelled-dunder), e.g.
# (K if flag else list).__len__: it may be list.__len__, which the rules don't model as a value.
class K:
    def __len__(self):
        return 5


flag = len("a") == 1
print((K if flag else list).__len__([1, 2]))
print((list if flag else K).__len__([1, 2, 3]))
