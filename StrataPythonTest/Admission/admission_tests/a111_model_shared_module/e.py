STORE = []


def put(x: int) -> int:
    STORE.append(x)
    return 0


def first() -> int:
    return STORE[0]
