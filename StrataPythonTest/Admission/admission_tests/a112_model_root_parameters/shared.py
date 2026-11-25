# filler and user both import this module, so a value that filler stores here may reach user.
ITEMS = []


def put(b: bool) -> int:
    ITEMS.append(b)
    return 0


def count() -> int:
    return len(ITEMS)
