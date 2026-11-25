# E's metaclass is type: isinstance follows the MRO.
import lib


def main() -> bool:
    return isinstance(1, lib.E)
