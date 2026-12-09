# A from-import with an alias rebinds the helper's global before main runs: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2.5)

from math import floor as helper

print(main())
