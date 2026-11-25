# iter of an instance of a class with __getitem__ and no __iter__ gives CPython's sequence iterator,
# a value of the type "iterator", which the type table holds. PyLate v0 doesn't analyse the module,
# which has a keyword-only parameter.
class G:
    def __getitem__(self, i: int) -> int:
        if i > 1:
            raise IndexError
        return i


def f(*, b: int = 0) -> int:
    return b


it = iter(G())
print(next(it), f())
