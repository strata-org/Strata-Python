# Outside code may pass give a model value, which it stores in shared.ITEMS.
import shared


def give(x: object) -> int:
    return shared.put(x)
