# main declares h, the helper's global, so the claim covers the store of h's definition: the stage
# would remove that store but keep the claim, so it doesn't inline h.
def h():
    return 1

def main():
    global h
    (h): int
    return h()

main()
