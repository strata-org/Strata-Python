# A second def rebinds the helper's global before main runs: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

def helper(x):
    return x * 10

print(main())
