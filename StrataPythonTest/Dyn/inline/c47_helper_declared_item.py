# main declares the item "h" of the module's globals, so the claim covers the store of h's
# definition: the stage would remove that store but keep the claim, so it doesn't inline h.
def h():
    return 1

def main():
    globals()["h"]: int
    return h()

main()
