# c42 with the claim on the module object's attribute h, which is the global h: the stage doesn't
# inline h either.
import sys

def h():
    return 1

def main():
    m = sys.modules[__name__]
    m.h: int
    return h()

main()
