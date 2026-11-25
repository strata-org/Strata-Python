# main's own function object with a get attribute that is a dict's pop: refused, as an attribute write.
def main():
    d = {"k": 1}
    m = main
    m.get = d.pop
    ys = [m.get("k") for _ in [0]]
    print(d["k"])

main()
