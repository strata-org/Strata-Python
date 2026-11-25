# setattr read while the module's own global of that name is still empty, so it is the built-in: refused.
def main():
    d = {"k": 1}
    e = ValueError()
    setattr(e, "get", d.pop)
    ys = [e.get("k") for _ in [0]]
    print("k" in d)

main()
setattr = 0
