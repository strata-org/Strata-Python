# A dict view's -= iterates its right operand too.
import lib


def main() -> None:
    d = {1: 2}
    v = d.keys()
    v -= lib.C()
    print(v)
