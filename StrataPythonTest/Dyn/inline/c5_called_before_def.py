# main is called before its helper is defined: refused, since main could run before the helper is bound.
def main():
    print(h(1))

main()

def h(x):
    return x
