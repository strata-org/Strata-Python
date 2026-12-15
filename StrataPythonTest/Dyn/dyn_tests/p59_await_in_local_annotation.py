# CPython 3.12 makes a function a coroutine function when an annotation in its body holds an await
# or an asynchronous comprehension, although its compiler never compiles that annotation. The
# translator lowers the function as a plain function: a known bug (docs/PythonToDyn.md §13.5).
def f():
    x: (await y)
    return 5


def g():
    x: [z async for z in y]
    return 6


r = f()
s = g()
print(type(r).__name__, type(s).__name__)
r.close()
s.close()
