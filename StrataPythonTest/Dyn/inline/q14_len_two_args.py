# len with two arguments inside a comprehension: refused.
def main():
    ys = [len("k", "j") for _ in [0]]
    print(ys)

main()
