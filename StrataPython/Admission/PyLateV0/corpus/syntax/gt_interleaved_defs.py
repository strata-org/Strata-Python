"""Defs and calls interleaved: each call reaches only defs bound before it.
"""
def helper(x: int) -> int:
    return x + 1


first = helper(1)


def main() -> None:
    print(helper(2))


main()
