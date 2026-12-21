# An uncaught exception with a chain of 1,000 exceptions, the most that the semantics prints, while
# the module's dict holds __dir__: no exception there is an AttributeError, so CPython's report
# calls no __dir__ and runs no code of the program.
def __dir__():
    print("module __dir__")
    return []
e = ValueError(0)
for i in range(1, 1000):
    x = ValueError(i)
    x.__cause__ = e
    e = x
raise e
