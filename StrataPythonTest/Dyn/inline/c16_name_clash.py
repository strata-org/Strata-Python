# A helper whose name main also binds, as a comprehension variable: the copy takes another root.
def g(x):
    cell = x + 1
    return cell

def main():
    ys = [g for g in [1, 2]]
    print(g(1), ys)

main()
