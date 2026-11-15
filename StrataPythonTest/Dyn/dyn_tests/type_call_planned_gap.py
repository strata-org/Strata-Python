# A call of a built-in iterator type: CPython refuses to make one, and the model stops with a gap.
print("before")
try:
    type(iter([]))()
except TypeError as ex:
    print("TypeError", ex)
