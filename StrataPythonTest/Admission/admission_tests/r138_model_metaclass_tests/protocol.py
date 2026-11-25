# P's metaclass, typing's protocol metaclass, decides isinstance: it raises for a protocol that
# isn't runtime-checkable.
import lib


def main() -> bool:
    return isinstance(1, lib.P)
