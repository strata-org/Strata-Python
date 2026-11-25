# A number's | doesn't iterate its right operand: C's __ror__ answers.
import lib


def main() -> int:
    return 1 | lib.C()
