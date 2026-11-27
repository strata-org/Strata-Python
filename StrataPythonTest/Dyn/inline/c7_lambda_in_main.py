# A lambda in main is a function of its own, which is no top-level helper: refused.
def main():
    f = lambda x: x
    print(f(1))

main()
