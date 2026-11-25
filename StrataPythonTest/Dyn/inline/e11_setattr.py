# setattr gives an exception a get attribute that is a dict's pop: refused, since the check refuses every read of
# the built-ins setattr and delattr.
def main():
    d = {"k": 1}
    e = ValueError()
    setattr(e, "get", d.pop)
    ys = [e.get("k") for _ in [0]]
    print("k" in d)

main()
