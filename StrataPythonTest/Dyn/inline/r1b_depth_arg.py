# The module body passes main to itself, and the helper calls its argument: refused, since main's global is
# read twice.
N = 600

def h(f):
    global N
    if N <= 0:
        return 0
    N = N - 1
    return f(f)

def main(f):
    return h(f)

print(main(main))
