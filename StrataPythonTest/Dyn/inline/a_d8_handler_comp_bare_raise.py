# A helper called from a comprehension in a handler of main; the handler then re-raises with a bare
# raise. Inlined.
def h(x):
    try:
        y = {}[x]
    except KeyError:
        return 0
    return 1

def main():
    try:
        try:
            y = {}["k"]
        except KeyError:
            z = [h(k) for k in ["a", "b"]]
            raise
    except KeyError as e:
        print("reraised", e)

main()
