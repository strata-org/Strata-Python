# An exception whose get attribute is a dict's pop, so the comprehension's get call removes d's key: refused,
# as an attribute write.
def main():
    d = {"k": 1}
    e = ValueError()
    e.get = d.pop
    ys = [e.get("k") for _ in [0]]
    print(d["k"])

main()
