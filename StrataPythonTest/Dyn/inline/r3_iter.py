# A comprehension's own iteration, and `in`, advance an iterator made before it. Refused: each comprehension's
# source is a call of iter, read through a variable.
def main():
    it = iter([1, 2, 3])
    pairs = [(x, y) for x in [1, 2] for y in it]
    print(pairs)
    it2 = iter([1, 2, 3])
    hits = [2 in it2 for k in [0, 1]]
    print(hits)
    it3 = iter([1, 2, 3])
    a = [x for x in it3]
    b = [x for x in it3]
    print(a, b)

main()
