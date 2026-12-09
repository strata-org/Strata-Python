# A walrus in a module-level comprehension writes the global, and so does one under `global n`.
[(n := i) for i in range(3)]
print(n)


def f():
    global m
    return [(m := i * 2) for i in range(3)]


print(f(), m)
