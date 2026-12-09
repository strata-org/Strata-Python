# After "del next", a read of next in main finds the builtin. Stand-in for a model function imported
# as "next" (from <model> import next): a count of writes that misses the delete still takes the
# global to hold the model function. CPython: the comprehension advances the iterator.
def next(it):
    return 0


def main():
    it = iter([1, 2, 3])
    r = [next(it) for _ in range(2)]
    return r, list(it)


del next
print(main())
