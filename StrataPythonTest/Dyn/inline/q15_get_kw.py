# get called with a keyword inside a comprehension: refused.
def main():
    d = {"a": 1}
    ys = [d.get("a", default=0) for _ in [0]]
    print(ys)

main()
