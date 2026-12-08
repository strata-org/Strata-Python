# main, defined first, with defaults: its helper is inlined, and main's own prologue binds the
# defaults that its function object keeps.
def main(xs=[], *, n=2):
    xs.append(h(n))
    print(xs)

def h(x):
    return x + 1

main()
