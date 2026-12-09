# A class statement rebinds the helper's global before main runs: refused.
def helper(x):
    return x + 1

def other(x):
    return x * 10

def main():
    return helper(2)

class helper:
    def __init__(self, x):
        self.v = x * 10

    def __repr__(self):
        return str(self.v)

print(main())
