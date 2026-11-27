# h can't raise, so its handler is pruned, but the loop after the try is still reached:
# h is inlined, and main keeps its record of the loop.
def h():
    return 1

def main():
    try:
        y = h()
    except Exception:
        y = 0
    for i in [1, 2]:
        print(i + y)

main()
