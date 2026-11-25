# C binds K as a class variable and as a method; the declaration doesn't say which one comes last.
import lib


def main() -> int:
    return len(lib.C.K())
