# c44 with a local annotation: after ref-to-reg its claim is on the value stored, and holds only on
# the runs that reach it, which none does once die raises, so the stage drops it with the rest.
def die():
    raise ValueError("x")

def main():
    die()
    x: int = 1
    return x

main()
