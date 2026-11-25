# A call of iter that reaches a comprehension's source through a conditional expression: the check doesn't
# follow it, and the lowering must not prove a run that iterates an iterator.
def main():
    xs = [1, 2, 3]
    it = iter(xs) if len(xs) > 0 else iter([])
    ys = [x for x in it]
    print(ys)

main()
