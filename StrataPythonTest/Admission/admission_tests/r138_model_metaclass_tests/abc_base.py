# B's metaclass, abc.ABCMeta, decides isinstance, e.g. through register.
import lib


def main() -> bool:
    return isinstance(1, lib.B)
