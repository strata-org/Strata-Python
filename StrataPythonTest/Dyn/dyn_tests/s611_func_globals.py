# A function's __globals__ stops with a gap.
def helper():
    return 1

def main():
    g = helper.__globals__
    return g["helper"] is helper

print(main())
