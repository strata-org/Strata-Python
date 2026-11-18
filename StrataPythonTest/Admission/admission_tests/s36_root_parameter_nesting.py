# A caller may pass a deeply nested tuple as b and a list that holds one as a, so a.count(b) may
# raise RecursionError, and the handler then changes the keys of the dict it iterates.
def f(a: list, b: tuple, n: int) -> None:
    d = [1]
    try:
        x = 1 // n
        d = {"a": 1}
        r = a.count(b)
    except Exception:
        for k in d:
            d.clear()
