# A helper called inside a comprehension, with a try of its own: inlined.
def h(r):
    try:
        return r["k"]
    except KeyError:
        return None
def main():
    xs = [h(r) for r in [{"k": 1}, {}]]
    print(xs)
main()
