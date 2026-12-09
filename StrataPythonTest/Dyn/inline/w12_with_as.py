# A with statement's target rebinds the helper's global before main runs: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

class CM:
    def __enter__(self):
        return other

    def __exit__(self, *a):
        return False

with CM() as helper:
    pass

print(main())
