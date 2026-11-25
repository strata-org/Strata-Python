# len bound by the module to a dict's pop: refused, since len is then not the built-in.
d = {"k": 1}
len = d.pop

def main():
    ys = [len("k") for _ in [0]]
    print("k" in d)

main()
