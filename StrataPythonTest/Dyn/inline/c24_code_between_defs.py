# main defined after its helper, with code between the two definitions: inlined, since main can only be called after its own definition, which comes after the helper's.
def h(x):
    return x + 1

print("between")

def main():
    print(h(1))

main()
