# A walrus in a module-level comprehension rebinds the helper's global: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

[(helper := other) for _ in [0]]

print(main())
