# A value that a model declares bytes may be a bytearray or a memoryview, so when a model declares
# bytes, a read that bytearray or memoryview has at an owner that the list doesn't hold is rejected
# (unmodelled-member): x.split on a parameter, and b.decode on the model's bytes.
import lib


def h(x) -> None:
    print(x.split(","))


b = lib.g()
print(b.decode())
