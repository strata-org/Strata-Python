# "except ValueError as helper" binds the helper's global, then deletes it: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

try:
    raise ValueError
except ValueError as helper:
    pass

try:
    print(main())
except NameError:
    print("NameError")
