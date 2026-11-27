# A helper that calls main: refused, since inlining would remove a frame at each level of the recursion.
N = 600

def h():
    global N
    if N <= 0:
        return 0
    N = N - 1
    return main()

def main():
    return h()

print(main())
