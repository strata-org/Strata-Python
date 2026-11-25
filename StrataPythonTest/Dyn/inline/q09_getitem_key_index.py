# An item read whose key's class has __index__ = a list's pop: the check accepts it; admission refuses the
# class, and the check relies on that.
def main():
    lst = [0, 0, 0]
    I = type("I", (), {"__index__": lst.pop})
    i = I()
    xs = [10, 20, 30]
    ys = [xs[i] for _ in [0]]
    print(lst)

main()
