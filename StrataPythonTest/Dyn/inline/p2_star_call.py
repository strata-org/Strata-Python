# A helper called with a starred argument: refused, since the call's arguments aren't a tuple display.
def h(x):
    return x

def main():
    xs = [1, 2]
    try:
        v = h(*xs)
    except TypeError:
        print("write call")
        return
    print("report", v)

main()
