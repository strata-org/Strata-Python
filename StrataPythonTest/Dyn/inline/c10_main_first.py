# main defined before its helper: inlined, since nothing runs between the two definitions.
def main():
    print([h(x) for x in [1, 2]])

def h(x):
    return x + 1

main()
