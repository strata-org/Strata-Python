# A dict view's | iterates its right operand, so C needs __iter__, not only __ror__.
import lib


def main() -> None:
    d = {1: 2}
    r = d.keys() | lib.C()
    print(r)
