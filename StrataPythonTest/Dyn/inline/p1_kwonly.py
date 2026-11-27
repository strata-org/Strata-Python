# A helper with a keyword-only parameter, called with one positional argument: refused, since binding the
# arguments isn't a plain tuple of them (CPython raises TypeError here).
def h(x, *, k):
    return x

def main():
    try:
        v = h(1)
    except TypeError:
        print("write call")
        return
    print("report", v)

main()
