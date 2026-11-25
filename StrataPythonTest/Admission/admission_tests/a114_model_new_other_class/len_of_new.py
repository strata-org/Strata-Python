# C's __new__ may return a D, so the rule doesn't read len(C()) as a len of a C: C's __len__ doesn't
# make it admitted, and the analysis-based rule model-special-methods checks it.
import lib


def main() -> int:
    return len(lib.C())
