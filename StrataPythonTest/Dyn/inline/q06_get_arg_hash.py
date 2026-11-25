# The argument of get, of a class whose __hash__ is a list's pop: the check accepts it; admission refuses the
# class, and the check relies on that.
def main():
    lst = [1, 2, 3]
    K = type("K", (), {"__hash__": lst.pop})
    k = K()
    d = {"a": 1}
    ys = [d.get(k, 0) for _ in [0]]
    print(lst)

main()
