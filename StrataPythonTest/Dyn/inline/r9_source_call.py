# A call of iter as a comprehension's source, directly and through a variable: refused.
def main():
    xs = [1, 2, 3]
    direct = [x for x in iter(xs)]
    it = iter(xs)
    through = [x for x in it]
    print(direct, through)

main()
