# Outside code may pass size a model value, e.g. size(lib.C()), although no module imports lib.
def size(x: object) -> int:
    return len(x)


def twice(n: int) -> int:
    return n + n
