# A helper called in a while loop of main: inlined.
def h(x):
    if x == 2:
        y = 5
    return x - 1 if x != 1 else y

def main():
    n = 3
    try:
        while n > 0:
            n = h(n)
        print("done", n)
    except UnboundLocalError:
        print("UnboundLocalError")

main()
