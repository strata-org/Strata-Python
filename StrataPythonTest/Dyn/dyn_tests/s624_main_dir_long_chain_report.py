# An uncaught exception with a chain of 1001 exceptions, while the module's dict holds __dir__: the
# run stops with a gap at the first cause, because the semantics stops on any cause while a
# module's dict holds __dir__, although no exception there is an AttributeError.
def __dir__():
    print("module __dir__")
    return []
e = ValueError(0)
for i in range(1, 1001):
    x = ValueError(i)
    x.__cause__ = e
    e = x
raise e
