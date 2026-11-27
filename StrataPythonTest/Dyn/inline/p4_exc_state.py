# The exception being handled across inlined helpers: h returns from its handler, and g's bare raise reads the
# exception that main's handler handles. Both helpers are inlined.
def h(d):
    try:
        return d["k"]
    except KeyError:
        return 0

def g():
    raise

def main():
    try:
        raise ValueError("v")
    except ValueError:
        print("h", h({}))
        try:
            g()
        except Exception as e:
            print("g raised", type(e).__name__)

main()
