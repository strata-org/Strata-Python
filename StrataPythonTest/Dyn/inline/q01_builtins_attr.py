# The built-in len replaced through __builtins__ before a comprehension calls it: the translator rejects
# __builtins__.
def main():
    d = {"k": 1}
    __builtins__.len = d.pop
    ys = [len("k") for _ in [0]]
    print("k" in d)

main()
