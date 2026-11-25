# An element with three items: the unpack raises before the key and the value run.
log = []
def key(x):
    log.append(x)
    return x
def f():
    try:
        d = {key(a): b for a, b in [(1, 2), (3, 4, 5)]}
    except ValueError as e:
        print("ValueError", e, log)

f()
