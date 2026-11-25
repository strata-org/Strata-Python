# E has no __len__, but its __new__ may return an F, which has one: the rule doesn't reject.
import lib


def main() -> int:
    return len(lib.E())
