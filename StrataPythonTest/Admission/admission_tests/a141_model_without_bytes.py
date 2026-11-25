# Without a model that declares bytes, no value of the program is a bytearray or a memoryview, so
# x.split on a parameter reads only str.split and bytes.split, which the list holds.
import lib


def h(x) -> None:
    print(x.split(","))


print(lib.g())
