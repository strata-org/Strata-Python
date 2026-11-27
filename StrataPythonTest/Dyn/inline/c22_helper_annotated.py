# A helper with annotations, which admission refuses too: refused.
def h(x: int) -> int:
    return x + 1

def main():
    print(h(1))

main()
