# h never raises, so the splice would prune the handler, and with it the claim on g, which also
# covers the store before the try: the stage doesn't inline h.
def h():
    return 1

def main():
    global g
    g = "s"
    try:
        r = h()
    except ValueError:
        (g): int
        r = 2
    return r

main()
