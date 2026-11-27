# A helper called from the module body, not from main: refused.
def h(x):
    return x

def main():
    print(1)

h(1)
main()
