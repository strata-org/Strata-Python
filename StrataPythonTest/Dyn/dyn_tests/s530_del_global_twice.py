# A global deleted twice: the second `del` raises NameError, with no exception as its context.
x = 1
del x
try:
    del x
except NameError as e:
    print(repr(e), e.__context__)
