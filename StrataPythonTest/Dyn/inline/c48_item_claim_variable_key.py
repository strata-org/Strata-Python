# The key of main's declaration is a value that the stage can't read, which may name h, the
# helper's global, so the stage doesn't inline h.
def h():
    return 1

def main():
    k = "h"
    globals()[k]: int
    return h()

main()
