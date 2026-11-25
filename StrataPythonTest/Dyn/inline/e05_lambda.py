# A lambda inside a comprehension is a function besides the module body and main: refused.
def main():
    fs = [(lambda: x) for x in [0]]
    print(len(fs))

main()
