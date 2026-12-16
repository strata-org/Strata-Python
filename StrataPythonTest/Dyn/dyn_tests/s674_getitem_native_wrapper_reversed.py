# A's __getitem__ is the slot wrapper of types.UnionType, which the model defines natively and
# which isn't on A's MRO, so CPython leaves A's sq_item empty and reversed() doesn't take A as a
# sequence. The model stops with a gap there.
U = type(int | str)


class A:
    __getitem__ = U.__getitem__

    def __len__(self):
        return 2


try:
    print(type(reversed(A())).__name__)
except TypeError as e:
    print("TypeError", e)
