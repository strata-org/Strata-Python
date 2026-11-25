# C binds Inner as a nested class and as a method.
import lib


def main() -> int:
    return len(lib.C.Inner())
