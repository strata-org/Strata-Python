# An assignment expression inside a comprehension binds a variable of main through its cell: refused.
def main():
    xs = [1, 2]
    y = 0
    out = [(y := v) for v in xs]
    print(out, y)

main()
