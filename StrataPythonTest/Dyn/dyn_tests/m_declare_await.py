# An await or an async list comprehension in a function-body annotation makes CPython 3.12's
# function a coroutine, though CPython never evaluates the annotation: the translator rejects
# such a function as a coroutine function and gives it a stub.
def g():
    x: await z() = 0
    return 1


def h(b):
    y: [a async for a in b] = 0
    return 1

