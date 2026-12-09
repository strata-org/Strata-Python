# A for target in another function rebinds the helper's global: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

def rebind():
    global helper
    for helper in [other]:
        pass

rebind()
print(main())
