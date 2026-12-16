# A's __getitem__ is tuple's slot wrapper of another name, __len__. CPython's slot update then
# doesn't match the wrapper to its __getitem__ slot, so A gets an sq_item and iter(A()) gives an
# iterator, whose first step raises TypeError. The model gives the iterator too, and stops with a
# gap where its first step binds the wrapper to an A.
class A:
    __getitem__ = tuple.__len__
try:
    it = iter(A())
    print("iter", type(it).__name__)
    print(next(it))
except TypeError as e:
    print("TypeError", e)
