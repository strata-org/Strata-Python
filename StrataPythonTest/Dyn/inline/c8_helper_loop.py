# A helper with a for loop: refused.
def h(xs):
    n = 0
    for x in xs:
        n = n + x
    return n

def main():
    print(h([1, 2]))

main()
