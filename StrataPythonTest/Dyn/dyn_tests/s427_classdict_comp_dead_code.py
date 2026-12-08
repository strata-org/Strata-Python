# Test: a comprehension in a class body that reads __classdict__ without binding it, in code that
# never runs: after a break in the body of A, in a function whose __classdict__ is a cell. It is
# rejected, as where it runs: CPython's compiler fails on most such comprehensions even in code
# that never runs, though not on this one, which reads f's cell.
def f():
    __classdict__ = 1

    def g():
        return __classdict__

    class A:
        while True:
            break
            ys = [__classdict__ for _ in (1,)]

    return A


print(f().__name__)
