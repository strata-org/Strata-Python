# A *args parameter may hold a model value, whatever its annotation.
def collect(*args: bool) -> int:
    return len(args)
