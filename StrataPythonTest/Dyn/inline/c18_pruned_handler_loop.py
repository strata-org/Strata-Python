# h can't raise, so the handler, and the loop in it, can't be reached once h is inlined:
# main's record of that loop would name blocks that are gone.
def h():
    return 1

def main():
    try:
        y = h()
    except Exception:
        for i in [1, 2]:
            print(i)
        y = 0
    print(y)

main()
