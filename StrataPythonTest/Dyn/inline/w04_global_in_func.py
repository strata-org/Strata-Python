# Another function rebinds the helper's global through a global statement: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

def rebind():
    global helper
    helper = other

rebind()
print(main())
