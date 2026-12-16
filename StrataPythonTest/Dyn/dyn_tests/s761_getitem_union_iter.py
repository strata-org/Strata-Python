# types.UnionType has a __getitem__ but no sq_item, so CPython's iter(int | str) raises TypeError.
# The model stops with a gap, because its UnionType's __getitem__ is a model class's slot wrapper.
U = int | str
try:
    it = iter(U)
    print("iter", type(it).__name__)
except TypeError as e:
    print("TypeError", e)
