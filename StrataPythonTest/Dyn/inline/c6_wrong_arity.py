# A helper called with more arguments than it has parameters: refused.
def h(x):
    return x

def main():
    try:
        print(h(1, 2))
    except TypeError:
        print("TypeError")

main()
