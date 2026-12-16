# types.GenericAlias has a __getitem__ but no sq_item, so CPython's reversed(list[int]) raises
# TypeError. The model stops with a gap, because its GenericAlias's __getitem__ is a model class's
# slot wrapper.
G = list[int]
try:
    print(type(reversed(G)).__name__)
except TypeError as e:
    print("TypeError", e)
