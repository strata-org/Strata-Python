# An attribute read of a class whose __getattr__ is a dict's pop: the check accepts it; admission refuses the
# class, and the check relies on that.
def main():
    d = {"k": 1}
    C = type("C", (), {"__getattr__": d.pop})
    c = C()
    ys = [c.k for _ in [0]]
    print("k" in d)

main()
