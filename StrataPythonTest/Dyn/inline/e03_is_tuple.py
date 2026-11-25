# `is` between two tuples inside a comprehension depends on how the tuples are allocated: refused.
def main():
    ys = [(1, 2) is (1, 2) for x in [0]]
    print(ys)

main()
