# The built-in len replaced through __import__ before a comprehension calls it: refused, as an attribute write.
def main():
    d = {"k": 1}
    b = __import__("builtins")
    b.len = d.pop
    ys = [len("k") for _ in [0]]
    print("k" in d)

main()
