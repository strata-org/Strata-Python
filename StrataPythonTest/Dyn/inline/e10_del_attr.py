# An attribute deleted, outside any comprehension: refused, as an attribute deletion.
def main():
    e = ValueError()
    e.x = 1
    del e.x
    ys = [len("k") for _ in [0]]
    print(ys)

main()
