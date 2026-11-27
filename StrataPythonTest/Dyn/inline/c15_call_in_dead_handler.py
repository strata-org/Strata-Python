# A helper whose call is in a handler that inlining makes unreachable: refused.
def h():
    return 1

def g(x):
    return x + 1

def main():
    try:
        y = h()
    except Exception:
        y = g(0)
    print(y)

main()
