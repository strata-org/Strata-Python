# A helper that can't raise, called in a try: main's handler blocks are pruned, and put back.
def h():
    return 1

def main():
    try:
        y = h()
    except Exception:
        print("caught")
        y = 0
    print(y)

main()
