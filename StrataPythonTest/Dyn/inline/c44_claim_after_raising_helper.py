# h always raises, so the splice would prune the rest of main, and with it the claim on g, which
# also covers the store before the call: the stage doesn't inline h.
def h():
    raise ValueError("no")

def main():
    global g
    g = "s"
    h()
    (g): int
    return 0

main()
