# As c15, with g's call in a comprehension inside the handler: the copy goes with the pruned handler, so
# the stage refuses the script.
def h():
    return 1

def g(x):
    return x + 1

def main():
    try:
        y = h()
    except Exception:
        y = [g(x) for x in [0]]
    print(y)

main()
