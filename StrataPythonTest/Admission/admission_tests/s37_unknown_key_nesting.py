# A caller may pass a chain of frozen dataclass instances as an element of items, so storing it
# as a key may raise RecursionError, and the handler then changes the keys of the dict it iterates.
def f(items: list, t: tuple) -> None:
    m = [1]
    seen = {}
    try:
        e = {t}
        m = {"a": 1}
        for k in items:
            seen[k] = True
    except RecursionError:
        for z in m:
            m.clear()
