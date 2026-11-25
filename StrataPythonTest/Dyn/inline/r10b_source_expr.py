# Calls of a list's pop inside a comprehension's source, behind a conditional expression and behind +: the check
# doesn't follow them, and the lowering must not prove them.
def main():
    xss = [[1], [2]]
    a = [x for x in (xss.pop() if len(xss) > 0 else [])]
    b = [x for x in xss.pop() + []]
    print(a, b, xss)

main()
