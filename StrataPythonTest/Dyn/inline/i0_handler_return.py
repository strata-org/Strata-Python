# A helper that returns from inside its handler, which this run takes: inlined.
def h(x):
    try:
        y = x["k"]
    except Exception:
        return []
    return [y]

def main():
    print(h({}))

main()
